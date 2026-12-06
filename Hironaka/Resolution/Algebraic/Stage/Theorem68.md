# Theorems 68 and 69: the functors `BO_m` and `BMO_m`

Module `Hironaka.Resolution.Algebraic.Stage.Theorem68`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `BO_m` and `BMO_m` specialize the dimension-free ordinary and marked order-reduction assignments to the canonical base `stage0` of dimension zero. The first is defined on positive orders `m` with maximal ideal order at most `m`; the second is defined on triples with positive mark equal to `m`. Both are definitions by applying the dimension-free constructions, with no additional fixed dimension bound on the input. They are the assignments of [Kol07, Theorems 68 and 69]; the properties of their transforms and pullbacks come from the dimension-free theorems.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Theorem68.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
