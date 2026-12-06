# The exceptional divisor over a chart of adapted coordinates

Module `Hironaka.Scheme.Smooth.ExceptionalChart`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The lemma `isPullback_subschemeMap_of_isPullback` restricts a cartesian square to a closed subscheme and its inverse image. Fix an adapted étale chart E for a center, with coordinate morphism g : U → 𝔸ⁿ_k, and a map φ from the blow-up of U along Z ∩ U to the blow-up of 𝔸ⁿ_k along the coordinate subspace L making the square of blow-ups over g cartesian; this square is a hypothesis of the results below. Then `comap_π_eq_comap_of_isPullback` identifies the local exceptional ideal with the ideal pulled back from the coordinate model blow-up. Thus `exceptionalMapOfIsPullback` gives the induced map to the model exceptional divisor, and `isPullback_exceptionalMapOfIsPullback` identifies its scheme as a base change over the ambient coordinate morphism. The map to the model exceptional divisor is étale as an étale base change. Composing with the model projection to the field gives `smoothOfRelativeDimension_exceptional_comap` of dimension n−1.

The center itself is the inverse image of the coordinate center (`isPullback_subschemeMap_toAffineSpace`). Cancelling this square from the bottom of the previous one shows that the local exceptional morphism to the restricted center is a base change of the model exceptional morphism. For r ≤ n this gives dimension r−1 in `smoothOfRelativeDimension_subschemeMap_exceptional_comap`. The composite version to the original center, `smoothOfRelativeDimension_subschemeMap_exceptional_comap_comp`, uses the open immersion of the restricted center into Z. These are two dimensions for different structure maps.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/ExceptionalChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
