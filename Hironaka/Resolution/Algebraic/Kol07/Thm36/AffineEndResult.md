# The end result of the affine resolution is smooth

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineEndResult`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`comap_stageMap_le_strictTransformSeq`: at every stage the total transform I·𝒪_{A_i} is contained in the strict transform of I, by iterating the one-step inclusion into the saturation. So points of the support of the strict transform map into V(I). `stageMap_mem_support_of_mem_center_support_of_isOrderSeq`: the centers of an `IsOrderSeq` sequence of mark 1 for (I, E) over a field of characteristic zero lie over V(I). `isRegular_of_smooth`: a scheme smooth over a field of characteristic zero is regular.

`smooth_composite_pullback_take` starts with a closed immersion having kernel I. At center j, suppose the strict transform of V(I) is an open subscheme of the smooth center over the base. Then the last scheme of the restricted prefix of length j is smooth over that base. The closed immersion from the last restricted stage into the ambient prefix has kernel the strict-transform ideal, giving the comparison.

`smooth_composite_BR_affine_of_smooth_center` applies this to an integral scheme embedded over a characteristic-zero field with kernel equal to the ambient triple ideal. It assumes a genuine first containing index, smoothness of that center, and that the center maps into the original ideal support. Regularity and the first-containing-index criterion give the necessary open immersion. The blow-up at the containing index is not performed on the strict transform.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AffineEndResult.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
