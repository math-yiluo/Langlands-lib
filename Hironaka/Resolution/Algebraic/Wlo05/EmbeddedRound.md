# The loop's round at stage `0`

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedRound`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`centerContains_cons_zero_iff` rewrites absorption at index zero of a sequence starting with center `D` as `D ≤ c`: inclusion of schemes reverses inclusion of their defining ideals. The two filter lemmas partition a finite member set by this test. `isolatedAt_cons_zero_I` computes the isolated ideal as the original ideal colon the reduced ideal of the union of the supplied absorbed supports. `isolatedAt_cons_zero_E` leaves the boundary unchanged and `remainingAt_cons_zero` identifies the surviving ideals with themselves, since no blowup has yet taken place.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedRound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
