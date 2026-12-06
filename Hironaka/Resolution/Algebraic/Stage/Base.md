# The base stage: dimension zero

Module `Hironaka.Resolution.Algebraic.Stage.Base`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`boZeroFunctor` and `bmoZeroFunctor` assign the empty blowup sequence to their dimension-zero classes. In `boZero` and `bmoZero` the terminal ideal is the original ideal, which is the unit ideal by `Triple.I_eq_top_of_hasDimLE_zero`. Its order is zero, strictly below the positive order bound or mark required by the class. Pullback and erasure preserve the empty sequence, which in the marked case also ignores empty boundary members. `stage0` packages these data at all marks for the induction of [Kol07, 70].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Base.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
