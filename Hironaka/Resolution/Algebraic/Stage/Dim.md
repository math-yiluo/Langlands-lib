# The dimension of a triple

Module `Hironaka.Resolution.Algebraic.Stage.Dim`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`AlgebraicGeometry.Triple.dim` chooses a relative dimension of the smooth structure morphism of a triple over a field. `hasDim_dim` extracts the chosen witness and `hasDimLE_dim` uses it to place the triple in the stage at its own dimension. The definition is by choice, not by computing a supremum of stalk dimensions. In particular it does not prescribe a numerical convention for empty schemes.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Dim.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
