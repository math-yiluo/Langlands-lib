# Restriction of the induced divisors to a hypersurface

Module `Hironaka.Scheme.BlowUpSequence.RestrictDivisors`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a perfect field k, let X be smooth, g : Y → X a closed immersion, E a divisor family and D a center whose subscheme lies in the image of g (ker g ≤ D). If D has simple normal crossings with E enlarged by the ideal of Y (`E.append g.ker`), `strictTransform_comap_blowUpMap_of_hasSncWith` shows that restricting the strict transform of each component of E to the blow-up of Y gives the strict transform of the restricted component. Its proof is stalkwise, in adapted blow-up charts: restriction is the quotient by the local equation of the strict transform of Y, and saturation by the exceptional coordinate commutes with this quotient for the principal ideals occurring in those charts (`map_iSup_colon_pow_eq_of_shape`). `totalTransform_comap_blowUpMap_of_hasSncWith` adds the exceptional component, which restricts to the exceptional divisor of the blow-up of Y.

`smooth_blowUpπ_comp_of_smooth'` and `IsSmooth.smooth_stageMap'` show, without a relative dimension, that the blow-up of a scheme smooth over a perfect field along a smooth center, and every stage of a smooth blow-up sequence, is smooth over k, by reducing on affine opens to the equidimensional case.

For X smooth over a field, `hasSncWith_append_of_le` shows: if E.append J has simple normal crossings, Z has simple normal crossings with E and J ≤ Z, then Z has simple normal crossings with E.append J. At a point of Z, a parameter of Z not assigned to a component of E is exchanged for an equation of J, which has a unit coefficient there. `appendTotalEquiv` swaps the slots of the new exceptional component and the appended strict transform, so that simple normal crossings transport through the reindexing (`isSnc_of_equiv`).

Let S be a smooth blow-up sequence over a perfect field whose centers lie in the strict transforms of V(J) and have simple normal crossings with the induced families E_i, and let E.append J have simple normal crossings. Then E_i with the strict transform of V(J) appended has simple normal crossings at each stage (`isSnc_totalTransformSeq_append`), each center has simple normal crossings with it (`hasSncWith_totalTransformSeq_append`), and `totalTransformSeq_comap_pullback` identifies the restriction of E_i to the i-th stage of the restricted sequence with the family induced on V(J) by the restriction of E. The general form for a closed immersion is `totalTransformSeq_comap_pullbackStageHom_mk`; all follow by induction from the one-step results.

`isNonzeroEverywhere_map_of_isClosedImmersion`: the push-forward along a closed immersion of an ideal sheaf nonzero at every point is nonzero at every point, since its stalks are preimages of stalks under surjective stalk maps.

## Watch for

The total transform of a family consists of the strict transforms of the old components together with the exceptional divisor, not the total transform of each ideal. The hypothesis of `totalTransformSeq_comap_pullback` that V(J) is smooth over k is not used.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/RestrictDivisors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
