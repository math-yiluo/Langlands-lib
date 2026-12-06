# Descent of closed subschemes along flat morphisms

Module `Hironaka.Scheme.BlowUp.Descent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`le_of_stalkIdeal_le` and `ext_stalkIdeal` make inclusion and equality of ideal sheaves detectable on stalk ideals (`stalkIdeal_mono` is the converse monotonicity), using the criterion on affine opens after localizing at maximal ideals. `stalkIdeal_eq_top_of_notMem_support` gives the unit stalk away from the support.

For flat `f`, `Scheme.Hom.comap_stalkMap_map_eq_self` contracts an extended stalk ideal to itself because the stalk map is flat and local, hence faithfully flat. Therefore `le_of_comap_le_of_flat` descends `f^*Z′ ≤ f^*Z` to `Z′ ≤ Z` if `V(Z)` is in the image of `f`: over that image use contraction, elsewhere `Z` is unit. `eq_of_comap_eq_of_flat` gets `Z = Z′` from `f⁻¹Z = f⁻¹Z′` when both `V(Z)` and `V(Z′)` lie in the image of `f`. `eq_of_comap_eq_of_agreeOn` allows two flat maps, each covering the respective support, when the inverse image ideals agree and the maps agree on their common closed subscheme. That last equality transfers the factorization through each target closed subscheme and gives the two inclusions.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
