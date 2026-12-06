# The dimension-free functors of Theorems 68 and 69

Module `Hironaka.Resolution.Algebraic.Stage.DimFree`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Triple.BOClassFree m` requires a positive `m` and maximal order at most `m`; `MarkedTriple.BMOClassFree m` requires a positive `m` equal to the triple's mark. The class lemmas place each input in the stage given by its chosen smooth relative dimension. Over a characteristic-zero field, `dimFreeBO` and `dimFreeBMO` use exactly that stage of the tower over the supplied base to assign the ordinary and marked sequences. Their order conditions and the absence of empty centers are inherited from this stage. The definitions do not assert functoriality by themselves when a pullback changes the chosen dimension.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/DimFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
