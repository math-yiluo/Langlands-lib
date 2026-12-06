# The tuning parameter and Corollary 101 at that parameter

Module `Hironaka.Resolution.Algebraic.Tuning.Parameter`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Local.tuningParam_one` and `tuningParam_two` compute the canonical tuning parameter `s(m) = max(m − 1, 1) · Lcm m` at the first two positive marks: `s(1) = 1` and `s(2) = 2`. `W_tuningParam_one` then identifies the tuned ideal at mark one with `I` itself by the formula for the first coefficient ideal.

For a scheme smooth of fixed relative dimension over a characteristic-zero field and `maxOrd I = m ≥ 1`, `tuning_iff_tuningParam`, `isDBalanced_W_tuningParam`, and `isMCInvariant_W_tuningParam` specialize Corollary 101's sequence equivalence and the two ideal conditions to `s(m)`. The equivalence uses the same boundary on both sides, with new mark `s(m)`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Parameter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
