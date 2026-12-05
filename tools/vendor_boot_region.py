#!/usr/bin/env python3
#
# SPDX-FileCopyrightText: The LineageOS Project
# SPDX-License-Identifier: Apache-2.0
#
"""Rewrite VENDOR_BOOT/dtb in a malbec target-files zip for ROW (TB390FU) or PRC (TB376FC).

TB390FU (ROW) and TB376FC (PRC) share one build. The only difference stock ABL
checks is the 4-byte `region,country` property in the three device trees it
matches (DTBs 17, 18 and 19 of the 19-DTB bundle): ABL compares it against the
3-byte region in devinfo and, on a mismatch or missing property, shows an error
and powers off.

Patching `VENDOR_BOOT/dtb` in the target-files archive before running
`sign_target_files_apks` (or `add_img_to_target_files -a`) and
`ota_from_target_files` produces a matching `vendor_boot.img`, `vbmeta.img`
(preserving verified boot), and sideloadable OTA zip from a single build:

    tools/vendor_boot_region.py --region PRC \
        lineage_malbec-target_files.zip lineage_malbec-target_files-TB376FC.zip
"""

import argparse
import shutil
import struct
import subprocess
import tempfile
import zipfile
from pathlib import Path

FDT_MAGIC = b'\xd0\x0d\xfe\xed'
REGIONS = (b'ROW\0', b'PRC\0')
EXPECTED_DTBS = (17, 18, 19)


def region_props(data):
    """Return (dtb_count, [(dtb_index, absolute_offset, value)]) for every
    region,country property in concatenated FDT blobs."""
    found, cursor, index, end = [], 0, 0, len(data)
    while cursor < end and data[cursor:cursor + 4] == FDT_MAGIC:
        total, struct_off, strings_off = struct.unpack_from('>III', data, cursor + 4)
        index += 1
        pos = cursor + struct_off
        while True:
            token = struct.unpack_from('>I', data, pos)[0]
            pos += 4
            if token == 1:  # FDT_BEGIN_NODE (alignment is relative to this FDT)
                pos = cursor + ((data.index(0, pos) - cursor + 4) & ~3)
            elif token in (2, 4):  # FDT_END_NODE / FDT_NOP
                pass
            elif token == 3:  # FDT_PROP
                length, nameoff = struct.unpack_from('>II', data, pos)
                pos += 8
                name_at = cursor + strings_off + nameoff
                if data[name_at:data.index(0, name_at)] == b'region,country':
                    found.append((index, pos, bytes(data[pos:pos + length])))
                pos = cursor + ((pos - cursor + length + 3) & ~3)
            elif token == 9:  # FDT_END
                break
            else:
                raise ValueError(f'unexpected FDT token {token} in DTB {index}')
        cursor += total
    return index, found


def patch_dtb(data, region):
    """Validate and rewrite region,country across EXPECTED_DTBS in concatenated DTBs."""
    count, found = region_props(data)
    if [i for i, _, _ in found] != list(EXPECTED_DTBS) or any(v not in REGIONS for _, _, v in found):
        raise SystemExit(f'unexpected region,country layout in {count} DTBs: {found}')
    want = region.encode() + b'\0'
    out = bytearray(data)
    for _, offset, _ in found:
        out[offset:offset + 4] = want
    return bytes(out)


def patch_target_files(src_path, dst_path, region):
    """Rewrite VENDOR_BOOT/dtb inside a target-files zip while preserving zip metadata."""
    if not src_path.is_file() or not zipfile.is_zipfile(src_path):
        raise SystemExit(f'{src_path}: expected a target-files zip archive')
    if not shutil.which('zip'):
        raise SystemExit(
            'zip command not found; required to update target-files zip without dropping symlink metadata'
        )
    with zipfile.ZipFile(src_path) as z:
        if 'VENDOR_BOOT/dtb' not in z.namelist():
            raise SystemExit(f'{src_path}: missing VENDOR_BOOT/dtb entry')
        src_dtb = z.read('VENDOR_BOOT/dtb')

    patched_dtb = patch_dtb(src_dtb, region)
    dst_resolved = dst_path.resolve()
    if src_path.resolve() != dst_resolved:
        dst_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src_path, dst_path)

    with tempfile.TemporaryDirectory() as tmp:
        dtb_path = Path(tmp) / 'VENDOR_BOOT/dtb'
        dtb_path.parent.mkdir(parents=True)
        dtb_path.write_bytes(patched_dtb)
        subprocess.run(['zip', '-q', '-X', str(dst_resolved), 'VENDOR_BOOT/dtb'], cwd=tmp, check=True)

    with zipfile.ZipFile(dst_path) as z:
        if z.read('VENDOR_BOOT/dtb') != patched_dtb:
            raise SystemExit(f'{dst_path}: updated VENDOR_BOOT/dtb verification mismatch')
        has_images_vendor_boot = 'IMAGES/vendor_boot.img' in z.namelist()

    changed = sum(x != y for x, y in zip(src_dtb, patched_dtb))
    print(f'{dst_path}: VENDOR_BOOT/dtb region,country -> {region} in DTBs {list(EXPECTED_DTBS)} '
          f'({changed} bytes differ)')
    if has_images_vendor_boot:
        print('Note: IMAGES/vendor_boot.img is present; run sign_target_files_apks or '
              'add_img_to_target_files -a so IMAGES/vendor_boot.img and IMAGES/vbmeta.img '
              'are rebuilt from VENDOR_BOOT/dtb.')


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    p.add_argument('--region', required=True, choices=['ROW', 'PRC'])
    p.add_argument('input', type=Path, help='input target-files zip')
    p.add_argument('output', type=Path, help='output target-files zip (may equal input)')
    a = p.parse_args()

    patch_target_files(a.input, a.output, a.region)


if __name__ == '__main__':
    main()
