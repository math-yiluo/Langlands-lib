# The restriction of an snc family to a smooth subscheme it has simple normal crossings with

Module `Hironaka.Resolution.Algebraic.Snc.RestrictSubscheme`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed immersion g into an ambient with regular stalks, suppose `Z = V(ker g)` has simple normal crossings with `E` (`HasSncWith`), and no member through a point of the subscheme has its stalk ideal contained in the kernel there. `isSncAt_comap_of_hasSncWith` obtains adapted parameters on the source by quotienting out the coordinates of the kernel. The stated noncontainment leaves the parameters for the boundary through the point among the surviving coordinates. If the source is smooth over a field, `isSnc_comap_of_hasSncWith` also obtains regularity of the pulled-back members, giving SNC.

`HasSncWith.of_isOpenImmersion_inclusion` transfers this condition from `Z` to `T` when `Z ≤ T` and `V(T) ⊆ V(Z)` is an open immersion: the two ideals have the same stalks along `V(T)` (`stalkIdeal_eq_of_isOpenImmersion_inclusion`). `not_stalkIdeal_le_of_specializes_notMem` supplies the noncontainment condition at a point if some generalization remains on the subscheme but avoids the boundary member: an inclusion of ideals would persist upon localization at that generalization, where the boundary ideal is a unit ideal. `not_stalkIdeal_le_of_isGenericPoint_notMem` is the case of an irreducible `V(T)` whose generic point is off the member.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Snc/RestrictSubscheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
