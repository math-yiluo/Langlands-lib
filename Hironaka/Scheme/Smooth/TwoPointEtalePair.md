# Two embedded smooth points of equal codimension are étale equivalent

Module `Hironaka.Scheme.Smooth.TwoPointEtalePair`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a perfect field, let X be smooth of relative dimension n and the center smooth of dimension n−r with r ≤ n. At a closed point of the center, `exists_etaleCoordinatesAdapted_germ_mem_maximalIdeal` supplies adapted étale coordinates whose germs vanish in the residue field. For two such closed points, the corresponding charts send both to the origin. Their affine fiber product over affine space has a point over the pair and étale projections. These give `exists_etale_pair_of_isClosed`: two étale maps from one affine scheme to X, taking one point to the two specified points, pulling back the same center ideal, and agreeing after composition with the structure map to Spec k. The equality of ideals comes from both being inverse images of the same coordinate-subspace ideal.

The variant `exists_etale_pair_of_isClosedImmersion` applies to the kernel ideal of a closed immersion X₁ → A, with A smooth of relative dimension n and X₁ smooth of relative dimension d over k, and to two points of X₁ whose images are closed in A. It obtains the dimension inequality from the surjection of local rings at the chosen closed point. Neither theorem requires the two specified points to have isomorphic residue fields.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/TwoPointEtalePair.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
