# The resolution of an embedded affine scheme

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Affine`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`CenterContains S I n` says that stage n is a center index and that the center contains the strict transform of V(I) as a closed subscheme. As ideals of the stage, this is the inequality center ≤ strict transform. `firstCenterIndex` is the least such index, or the length of S if none exists. When some index has a containing center, `firstCenterIndex_of_exists` says the least one does, `not_centerContains_of_lt_firstCenterIndex` that no smaller one does, and `firstCenterIndex_lt_length` that it is below the length; `firstCenterIndex_le_length` holds always.

For a characteristic-zero triple TA and a morphism `emb` to its ambient scheme, `BR_affine` pulls back the prefix of `BP TA` strictly before the first containing center. `length_BR_affine` gives the minimum of that index and the length of `BP TA`, using length preservation by structural pullback. This definition neither erases empty centers nor assumes that `emb` is a closed immersion; those conditions arise in the geometric comparison theorems.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
