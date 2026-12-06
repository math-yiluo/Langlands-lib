# The stage index of a sequence after deleting its empty blow-ups

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.EraseEmptyIndex`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`eraseIdx S m` counts the centers not defined by the unit ideal among the first m steps of S. The defining recursion skips a unit center and adds one for every other center, so `eraseIdx_mono` is monotonic in m. `eraseEmpty_take` identifies the corresponding prefix of the erased sequence with the erasure of the original prefix.

At a nonempty center, `centerContains_eraseEmpty_iff` preserves the condition of containing the strict transform at the adjusted index. If an earlier empty step is deleted, the blow-up is an isomorphism and its strict transform is ordinary pullback, so containment transports through it. `exists_eraseIdx_eq` lifts each center index of the erased sequence to a nonempty center, and `exists_eraseIdx_eq_of_lt` lifts indices below `eraseIdx S n` to indices below n.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/EraseEmptyIndex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
