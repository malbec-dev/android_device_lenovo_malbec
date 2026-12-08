// SPDX-FileCopyrightText: The LineageOS Project
// SPDX-License-Identifier: Apache-2.0
package org.lineageos.malbec;

import android.bluetooth.BluetoothAdapter;
import android.bluetooth.BluetoothDevice;
import android.bluetooth.BluetoothGatt;
import android.bluetooth.BluetoothGattCallback;
import android.bluetooth.BluetoothGattCharacteristic;
import android.bluetooth.BluetoothGattService;
import android.bluetooth.BluetoothManager;
import android.bluetooth.BluetoothProfile;
import android.bluetooth.BluetoothStatusCodes;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.hardware.input.InputManager;
import android.os.Handler;
import android.os.HandlerThread;
import android.os.PowerManager;
import android.os.SystemClock;
import android.os.SystemProperties;
import android.os.UEventObserver;
import android.text.TextUtils;
import android.util.Slog;
import android.view.InputDevice;

import com.android.server.SystemService;

import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Locale;
import java.util.Set;
import java.util.UUID;

/**
 * Coordinates Lenovo's native {@code FE41} power/wake commands for magnetic-dock
 * active styluses (e.g. Lenovo Tab Pen Pro 2) over BLE GATT:
 * <ul>
 *   <li>Undock ({@code UEVENT_TO=PEN_FRAMEWORK}, {@code TYPE=QI}, {@code ATTACHED=0}):
 *       writes {@code {0x05, 0x05}} ({@code wake}) to wake the tip MCU immediately.</li>
 *   <li>Docked full charge ({@code ATTACHED=1}, 3 consecutive {@code CHARGING_STATE=Full}
 *       uevents): writes {@code {0x05, 0x03}} ({@code dock-sleep}) for deep sleep.</li>
 * </ul>
 */
public final class StylusWakeService extends SystemService {
    private static final String TAG = "MalbecStylusWake";

    private static final String PROP_ENABLE = "persist.sys.malbec.stylus_wake_enable";

    private static final String UEVENT_MATCH = "UEVENT_TO=PEN_FRAMEWORK";
    private static final String ZERO_MAC = "00:00:00:00:00:00";

    private static final int PEN_VENDOR_ID = 0x17ef;
    private static final int PEN_PRODUCT_ID_PLUS = 0x617f;
    private static final int PEN_PRODUCT_ID_PRO_2 = 0x622e;
    private static final String PEN_NAME_PREFIX = "Lenovo Tab Pen";
    private static final String PEN_PRO_NAME_PREFIX = "Lenovo Tab Pen Pro";
    private static final String PEN_PLUS_NAME_PREFIX = "Lenovo Tab Pen Plus";

    private static final UUID SVC_LENOVO_PEN =
            UUID.fromString("0000fe40-cc7a-482a-984a-7f2ed5b3e512");
    private static final UUID CHAR_LENOVO_PEN_CMD =
            UUID.fromString("0000fe41-cc7a-482a-984a-7f2ed5b3e512");
    private static final byte[] CMD_WAKE = new byte[] { 0x05, 0x05 };
    private static final byte[] CMD_DOCK_SLEEP = new byte[] { 0x05, 0x03 };

    private static final int FULL_SLEEP_CONFIRM_COUNT = 3;
    private static final long COOLDOWN_MS = 1_500L;
    private static final long WRITE_RETRY_DELAY_MS = 200L;
    private static final long GATT_SESSION_TIMEOUT_MS = 5_000L;
    private static final long WAKE_LOCK_TIMEOUT_MS = 6_000L;

    private enum DockState {
        UNKNOWN,
        DOCKED,
        UNDOCKED,
    }

    private HandlerThread mThread;
    private Handler mHandler;
    private PowerManager.WakeLock mWakeLock;
    private PowerManager.WakeLock mUEventWakeLock;
    private InputManager mInputManager;
    private BluetoothAdapter mAdapter;

    private DockState mDockState = DockState.UNKNOWN;
    private String mLastPenMac;
    private int mConsecutiveFullCount;
    private boolean mFullSleepSent;

    private BluetoothDevice mActiveDevice;
    private BluetoothGatt mActiveGatt;
    private BluetoothGattCharacteristic mActiveChar;
    private byte[] mActiveCmd;
    private String mActiveCmdLabel;
    private byte[] mPendingCmd;
    private String mPendingCmdLabel;
    private long mActiveStartMs;
    private boolean mRetried;

    private byte[] mLastSentCmd;
    private long mLastSentMs = -COOLDOWN_MS;

    private final Runnable mSessionTimeoutRunnable = () -> safeRun(() -> {
        if (mActiveGatt == null) {
            return;
        }
        String mac = (mActiveDevice != null) ? anonymizeMac(mActiveDevice.getAddress()) : "null";
        Slog.w(TAG, "FE41 " + mActiveCmdLabel + " timed out for " + mac);
        failSession();
    });

    private final Runnable mRetryWriteRunnable = () -> safeRun(() -> {
        if (mActiveGatt == null || mActiveChar == null || mActiveCmd == null) {
            return;
        }
        if (!promotePendingCommand()) {
            sendActiveWrite();
        }
    });

    private final BroadcastReceiver mReceiver = new BroadcastReceiver() {
        @Override
        public void onReceive(Context context, Intent intent) {
            if (intent == null) {
                return;
            }
            safeRun(() -> handleBroadcast(intent));
        }
    };

    private final UEventObserver mUEventObserver = new UEventObserver() {
        @Override
        public void onUEvent(UEvent event) {
            if (event == null || !"QI".equals(event.get("TYPE"))) {
                return;
            }
            final String attached = event.get("ATTACHED");
            final String mac = event.get("MAC");
            final String chargingState = event.get("CHARGING_STATE");
            final boolean isDetach = "0".equals(attached);
            if (isDetach && mUEventWakeLock != null) {
                // Plain refcounted handoff lock bridging UEventThread -> mHandler so
                // the AP cannot re-suspend right after a Hall IRQ wakeup.
                mUEventWakeLock.acquire();
            }
            boolean posted = mHandler.post(() -> {
                try {
                    safeRun(() -> handleQiUEvent(attached, mac, chargingState));
                } finally {
                    if (isDetach && mUEventWakeLock != null) {
                        mUEventWakeLock.release();
                    }
                }
            });
            if (!posted && isDetach && mUEventWakeLock != null) {
                mUEventWakeLock.release();
            }
        }
    };

    private final BluetoothGattCallback mGattCallback = new BluetoothGattCallback() {
        @Override
        public void onConnectionStateChange(BluetoothGatt gatt, int status, int newState) {
            safeRun(() -> {
                if (gatt != mActiveGatt) {
                    if (newState == BluetoothProfile.STATE_DISCONNECTED) {
                        try {
                            gatt.close();
                        } catch (RuntimeException ignored) {
                        }
                    }
                    return;
                }
                if (newState == BluetoothProfile.STATE_CONNECTED) {
                    if (!gatt.discoverServices()) {
                        String macStr = (mActiveDevice != null)
                                ? anonymizeMac(mActiveDevice.getAddress())
                                : "null";
                        Slog.w(TAG, "discoverServices() returned false for " + macStr);
                        failSession();
                    }
                } else {
                    Slog.w(TAG, "GATT disconnected/failed before " + mActiveCmdLabel
                            + " completed (status=" + status + ", state=" + newState + ")");
                    failSession();
                }
            });
        }

        @Override
        public void onServicesDiscovered(BluetoothGatt gatt, int status) {
            safeRun(() -> {
                if (gatt != mActiveGatt) {
                    return;
                }
                String macStr = (mActiveDevice != null)
                        ? anonymizeMac(mActiveDevice.getAddress())
                        : "null";
                if (status != BluetoothGatt.GATT_SUCCESS) {
                    Slog.w(TAG, "GATT service discovery failed for " + macStr
                            + " (status=" + status + ")");
                    failSession();
                    return;
                }
                BluetoothGattService svc = gatt.getService(SVC_LENOVO_PEN);
                BluetoothGattCharacteristic ch =
                        (svc != null) ? svc.getCharacteristic(CHAR_LENOVO_PEN_CMD) : null;
                if (ch == null) {
                    Slog.w(TAG, "Stylus " + macStr + " does not expose FE40/FE41; skipping");
                    finishSession();
                    return;
                }
                mActiveChar = ch;
                if (!promotePendingCommand()) {
                    sendActiveWrite();
                }
            });
        }

        @Override
        public void onCharacteristicWrite(
                BluetoothGatt gatt, BluetoothGattCharacteristic characteristic, int status) {
            safeRun(() -> {
                if (gatt != mActiveGatt) {
                    return;
                }
                if (status == BluetoothGatt.GATT_SUCCESS) {
                    long now = SystemClock.elapsedRealtime();
                    long elapsedMs = now - mActiveStartMs;
                    String macStr = (mActiveDevice != null)
                            ? anonymizeMac(mActiveDevice.getAddress())
                            : "null";
                    Slog.i(TAG, "Sent FE41 " + mActiveCmdLabel + " to " + macStr
                            + " in " + elapsedMs + " ms");
                    mLastSentCmd = mActiveCmd;
                    mLastSentMs = now;
                    if (!promotePendingCommand()) {
                        finishSession();
                    }
                } else {
                    retryOrFinish("onCharacteristicWrite status=" + status);
                }
            });
        }
    };

    public StylusWakeService(Context context) {
        super(context);
    }

    @Override
    public void onStart() {
        // No exported binder API; coordinates dock uevents with BLE FE41 writes.
    }

    @Override
    public void onBootPhase(int phase) {
        if (phase != PHASE_BOOT_COMPLETED) {
            return;
        }
        mThread = new HandlerThread(TAG);
        mThread.start();
        mHandler = new Handler(mThread.getLooper());

        PowerManager pm = getContext().getSystemService(PowerManager.class);
        if (pm != null) {
            mWakeLock = pm.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, TAG + ":wake");
            mWakeLock.setReferenceCounted(false);
            mUEventWakeLock = pm.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, TAG + ":uevent");
            mUEventWakeLock.setReferenceCounted(true);
        }

        mInputManager = getContext().getSystemService(InputManager.class);
        BluetoothManager btManager = getContext().getSystemService(BluetoothManager.class);
        mAdapter = (btManager != null) ? btManager.getAdapter() : null;

        IntentFilter filter = new IntentFilter();
        filter.addAction(BluetoothAdapter.ACTION_STATE_CHANGED);
        filter.addAction(BluetoothDevice.ACTION_BOND_STATE_CHANGED);
        getContext().registerReceiverForAllUsers(
                mReceiver, filter, null, mHandler, Context.RECEIVER_EXPORTED);

        mUEventObserver.startObserving(UEVENT_MATCH);
        Slog.i(TAG, "Started magnetic-dock stylus wake observer");
    }

    @Override
    public void onUserSwitching(TargetUser from, TargetUser to) {
        if (mHandler == null || to == null) {
            return;
        }
        final int newUserId = to.getUserIdentifier();
        mHandler.post(() -> safeRun(() -> {
            Slog.i(TAG, "User switching to " + newUserId + "; resetting stylus wake session");
            finishSession();
            mLastPenMac = null;
            mDockState = DockState.UNKNOWN;
            mConsecutiveFullCount = 0;
            mFullSleepSent = false;
            mLastSentCmd = null;
            mLastSentMs = -COOLDOWN_MS;
        }));
    }

    private void safeRun(Runnable action) {
        try {
            action.run();
        } catch (RuntimeException e) {
            Slog.w(TAG, "Ignoring unexpected error in stylus wake handler", e);
        }
    }

    private boolean isBluetoothOn() {
        return mAdapter != null && mAdapter.getState() == BluetoothAdapter.STATE_ON;
    }

    private void acquireWakeLock() {
        if (mWakeLock != null) {
            mWakeLock.acquire(WAKE_LOCK_TIMEOUT_MS);
        }
    }

    private void releaseWakeLock() {
        if (mWakeLock != null && mWakeLock.isHeld()) {
            mWakeLock.release();
        }
    }

    private void handleBroadcast(Intent intent) {
        String action = intent.getAction();
        if (BluetoothAdapter.ACTION_STATE_CHANGED.equals(action)) {
            int state = intent.getIntExtra(BluetoothAdapter.EXTRA_STATE, BluetoothAdapter.ERROR);
            if (state == BluetoothAdapter.STATE_ON) {
                mConsecutiveFullCount = 0;
                mFullSleepSent = false;
            } else if (state == BluetoothAdapter.STATE_OFF
                    || state == BluetoothAdapter.STATE_TURNING_OFF) {
                mConsecutiveFullCount = 0;
                mFullSleepSent = false;
                finishSession();
            }
            return;
        }

        if (BluetoothDevice.ACTION_BOND_STATE_CHANGED.equals(action)) {
            int bondState = intent.getIntExtra(
                    BluetoothDevice.EXTRA_BOND_STATE, BluetoothDevice.ERROR);
            if (bondState != BluetoothDevice.BOND_NONE) {
                return;
            }
            BluetoothDevice dev = intent.getParcelableExtra(
                    BluetoothDevice.EXTRA_DEVICE, BluetoothDevice.class);
            if (dev != null && mLastPenMac != null
                    && mLastPenMac.equalsIgnoreCase(dev.getAddress())
                    && mDockState != DockState.DOCKED) {
                mLastPenMac = null;
            }
            if (sameDevice(dev, mActiveDevice)) {
                finishSession();
            }
        }
    }

    private void handleQiUEvent(String attached, String mac, String chargingState) {
        if ("1".equals(attached)) {
            onAttached(mac, chargingState);
        } else if ("0".equals(attached)) {
            onDetached();
        }
    }

    private void onAttached(String mac, String chargingState) {
        boolean wasDocked = (mDockState == DockState.DOCKED);
        mDockState = DockState.DOCKED;

        if (!TextUtils.isEmpty(mac) && !ZERO_MAC.equals(mac)) {
            String normalized = mac.toUpperCase(Locale.US);
            if (BluetoothAdapter.checkBluetoothAddress(normalized)) {
                mLastPenMac = normalized;
            }
        }

        if (!wasDocked) {
            Slog.d(TAG, "Pen docked (mac=" + anonymizeMac(mLastPenMac) + ")");
            if (mActiveGatt != null) {
                Slog.d(TAG, "Pen docked while command active; cancelling");
                finishSession();
            }
        }

        if ("Full".equalsIgnoreCase(chargingState)) {
            mConsecutiveFullCount++;
            if (mConsecutiveFullCount >= FULL_SLEEP_CONFIRM_COUNT && !mFullSleepSent) {
                if (sendCommand(CMD_DOCK_SLEEP, "dock-sleep")) {
                    mFullSleepSent = true;
                } else {
                    mConsecutiveFullCount = 0;
                }
            }
        } else {
            mConsecutiveFullCount = 0;
            mFullSleepSent = false;
        }
    }

    private void onDetached() {
        if (mDockState == DockState.UNDOCKED) {
            Slog.d(TAG, "Ignoring duplicate undock uevent while already undocked");
            return;
        }
        mDockState = DockState.UNDOCKED;
        mConsecutiveFullCount = 0;
        mFullSleepSent = false;

        sendCommand(CMD_WAKE, "wake");
    }

    private boolean sendCommand(byte[] cmd, String label) {
        if (!SystemProperties.getBoolean(PROP_ENABLE, true)) {
            Slog.d(TAG, "Disabled via " + PROP_ENABLE + "; skipping " + label);
            return false;
        }
        if (!isBluetoothOn()) {
            Slog.d(TAG, "Bluetooth unavailable; skipping " + label);
            return false;
        }

        BluetoothDevice target = resolveStylusDevice();
        if (target == null || !target.isConnected()) {
            Slog.d(TAG, "No connected bonded stylus device found for " + label
                    + " (mac=" + anonymizeMac(mLastPenMac) + ")");
            return false;
        }

        long now = SystemClock.elapsedRealtime();
        if (mActiveGatt != null && sameDevice(target, mActiveDevice)) {
            if (Arrays.equals(mActiveCmd, cmd) || Arrays.equals(mPendingCmd, cmd)) {
                Slog.d(TAG, "Duplicate FE41 " + label + " already active/queued; skipping");
                return true;
            }
            if (mActiveChar == null) {
                mActiveCmd = cmd;
                mActiveCmdLabel = label;
                mActiveStartMs = now;
                mPendingCmd = null;
                mPendingCmdLabel = null;
                acquireWakeLock();
                mHandler.removeCallbacks(mSessionTimeoutRunnable);
                mHandler.postDelayed(mSessionTimeoutRunnable, GATT_SESSION_TIMEOUT_MS);
                Slog.d(TAG, "Replaced pre-write FE41 command with " + label
                        + " (" + formatHex(cmd) + ")");
                return true;
            }
            mPendingCmd = cmd;
            mPendingCmdLabel = label;
            Slog.d(TAG, "Queued FE41 " + label + " (" + formatHex(cmd) + ") after "
                    + mActiveCmdLabel);
            return true;
        }

        if (mLastSentCmd != null && Arrays.equals(cmd, mLastSentCmd)
                && (now - mLastSentMs) < COOLDOWN_MS) {
            Slog.d(TAG, "Within cooldown; skipping " + label);
            return false;
        }

        finishSession();

        Slog.i(TAG, "Sending FE41 " + label + " (" + formatHex(cmd) + ") to "
                + target.getAnonymizedAddress());

        BluetoothGatt gatt = target.connectGatt(
                getContext(),
                false,
                mGattCallback,
                BluetoothDevice.TRANSPORT_LE,
                BluetoothDevice.PHY_LE_1M_MASK,
                mHandler);
        if (gatt == null) {
            Slog.w(TAG, "connectGatt() returned null for " + target.getAnonymizedAddress());
            return false;
        }
        mActiveGatt = gatt;
        mActiveDevice = target;
        mActiveCmd = cmd;
        mActiveCmdLabel = label;
        mActiveStartMs = now;
        mRetried = false;
        acquireWakeLock();
        mHandler.postDelayed(mSessionTimeoutRunnable, GATT_SESSION_TIMEOUT_MS);
        return true;
    }

    private void sendActiveWrite() {
        if (mActiveGatt == null || mActiveChar == null || mActiveCmd == null) {
            return;
        }
        int rc = mActiveGatt.writeCharacteristic(
                mActiveChar, mActiveCmd, BluetoothGattCharacteristic.WRITE_TYPE_DEFAULT);
        if (rc != BluetoothStatusCodes.SUCCESS) {
            retryOrFinish("writeCharacteristic rc=" + rc);
        }
    }

    private boolean promotePendingCommand() {
        if (mPendingCmd == null) {
            return false;
        }
        mActiveCmd = mPendingCmd;
        mActiveCmdLabel = mPendingCmdLabel;
        mPendingCmd = null;
        mPendingCmdLabel = null;
        mActiveStartMs = SystemClock.elapsedRealtime();
        mRetried = false;
        acquireWakeLock();
        mHandler.removeCallbacks(mSessionTimeoutRunnable);
        mHandler.postDelayed(mSessionTimeoutRunnable, GATT_SESSION_TIMEOUT_MS);
        sendActiveWrite();
        return true;
    }

    private void retryOrFinish(String reason) {
        if (mPendingCmd != null && mActiveGatt != null && mActiveChar != null) {
            Slog.w(TAG, "FE41 " + mActiveCmdLabel + " failed (" + reason
                    + "); promoting queued " + mPendingCmdLabel);
            promotePendingCommand();
            return;
        }
        if (!mRetried && mActiveGatt != null && mActiveChar != null && mActiveCmd != null) {
            mRetried = true;
            Slog.w(TAG, "FE41 " + mActiveCmdLabel + " write failed (" + reason
                    + "); retrying in " + WRITE_RETRY_DELAY_MS + " ms");
            mHandler.postDelayed(mRetryWriteRunnable, WRITE_RETRY_DELAY_MS);
        } else {
            String macStr = (mActiveDevice != null)
                    ? anonymizeMac(mActiveDevice.getAddress())
                    : "null";
            Slog.w(TAG, "FE41 " + mActiveCmdLabel + " failed for " + macStr
                    + " (" + reason + ")");
            failSession();
        }
    }

    private void failSession() {
        boolean wasDockSleep = Arrays.equals(mActiveCmd, CMD_DOCK_SLEEP);
        byte[] pendingCmd = mPendingCmd;
        String pendingLabel = mPendingCmdLabel;
        finishSession();
        if (wasDockSleep) {
            mConsecutiveFullCount = 0;
            mFullSleepSent = false;
        }
        if (pendingCmd != null) {
            sendCommand(pendingCmd, pendingLabel);
        }
    }

    private void finishSession() {
        if (mHandler != null) {
            mHandler.removeCallbacks(mSessionTimeoutRunnable);
            mHandler.removeCallbacks(mRetryWriteRunnable);
        }
        BluetoothGatt g = mActiveGatt;
        mActiveGatt = null;
        if (g != null) {
            try {
                g.disconnect();
            } catch (RuntimeException ignored) {
            }
            try {
                g.close();
            } catch (RuntimeException ignored) {
            }
        }
        mActiveChar = null;
        mActiveDevice = null;
        mActiveCmd = null;
        mActiveCmdLabel = null;
        mPendingCmd = null;
        mPendingCmdLabel = null;
        mRetried = false;
        releaseWakeLock();
    }

    private BluetoothDevice resolveStylusDevice() {
        if (mLastPenMac != null) {
            // Qi dock reported the exact BT MAC; never fall through if unbonded.
            return findBondedByAddress(mLastPenMac);
        }
        Set<BluetoothDevice> bonded = mAdapter.getBondedDevices();
        if (bonded == null || bonded.isEmpty()) {
            return null;
        }

        Set<String> pro2Addrs = new HashSet<>();
        Set<String> plusAddrs = new HashSet<>();
        collectConnectedPenInputAddresses(pro2Addrs, plusAddrs);

        BluetoothDevice best = null;
        int bestPriority = -1;
        for (BluetoothDevice device : bonded) {
            if (device == null || TextUtils.isEmpty(device.getAddress())) {
                continue;
            }
            String upper = device.getAddress().toUpperCase(Locale.US);
            if (plusAddrs.contains(upper)) {
                continue;
            }
            if (!device.isConnected()) {
                continue;
            }
            int priority = -1;
            if (pro2Addrs.contains(upper)) {
                priority = 3;
            } else {
                String name = device.getName();
                if (name != null && name.regionMatches(
                        true, 0, PEN_PLUS_NAME_PREFIX, 0, PEN_PLUS_NAME_PREFIX.length())) {
                    continue;
                }
                if (name != null && name.regionMatches(
                        true, 0, PEN_PRO_NAME_PREFIX, 0, PEN_PRO_NAME_PREFIX.length())) {
                    priority = 2;
                } else if (isStylusDevice(device)) {
                    priority = 1;
                }
            }
            if (priority >= 0 && (best == null
                    || priority > bestPriority
                    || (priority == bestPriority
                            && upper.compareTo(best.getAddress().toUpperCase(Locale.US)) < 0))) {
                best = device;
                bestPriority = priority;
            }
        }
        return best;
    }

    private void collectConnectedPenInputAddresses(Set<String> pro2Addrs, Set<String> plusAddrs) {
        if (mInputManager == null) {
            return;
        }
        for (int id : mInputManager.getInputDeviceIds()) {
            InputDevice input = mInputManager.getInputDevice(id);
            if (input == null || input.getVendorId() != PEN_VENDOR_ID) {
                continue;
            }
            String btAddr = input.getBluetoothAddress();
            if (TextUtils.isEmpty(btAddr)) {
                continue;
            }
            String upper = btAddr.toUpperCase(Locale.US);
            int pid = input.getProductId();
            if (pid == PEN_PRODUCT_ID_PRO_2) {
                pro2Addrs.add(upper);
            } else if (pid == PEN_PRODUCT_ID_PLUS) {
                plusAddrs.add(upper);
            }
        }
    }

    private BluetoothDevice findBondedByAddress(String mac) {
        if (mAdapter == null || TextUtils.isEmpty(mac)) {
            return null;
        }
        Set<BluetoothDevice> bonded = mAdapter.getBondedDevices();
        if (bonded == null) {
            return null;
        }
        for (BluetoothDevice device : bonded) {
            if (mac.equalsIgnoreCase(device.getAddress())) {
                return device;
            }
        }
        return null;
    }

    private static boolean isStylusDevice(BluetoothDevice device) {
        byte[] meta = device.getMetadata(BluetoothDevice.METADATA_DEVICE_TYPE);
        if (meta != null && BluetoothDevice.DEVICE_TYPE_STYLUS.equals(
                new String(meta, StandardCharsets.UTF_8))) {
            return true;
        }
        String name = device.getName();
        return name != null && name.regionMatches(
                true, 0, PEN_NAME_PREFIX, 0, PEN_NAME_PREFIX.length());
    }

    private static String anonymizeMac(String mac) {
        if (TextUtils.isEmpty(mac) || mac.length() < 8) {
            return "null";
        }
        return "XX:XX:XX:XX:" + mac.substring(mac.length() - 5);
    }

    private static String formatHex(byte[] cmd) {
        if (cmd == null || cmd.length == 0) {
            return "";
        }
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < cmd.length; i++) {
            if (i > 0) {
                sb.append(' ');
            }
            sb.append(String.format(Locale.US, "%02x", cmd[i] & 0xFF));
        }
        return sb.toString();
    }

    private static boolean sameDevice(BluetoothDevice a, BluetoothDevice b) {
        return a != null && b != null && TextUtils.equals(a.getAddress(), b.getAddress());
    }
}
