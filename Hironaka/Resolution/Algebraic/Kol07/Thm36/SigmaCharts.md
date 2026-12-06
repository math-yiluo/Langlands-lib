# The coproduct of fibre-square charts as an admissible pair

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.SigmaCharts`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For morphisms `j i : W i ⟶ B i`, `isPullback_sigmaMap` identifies the square over the inclusion of the i-th summand of `∐ B` with `j i`. The proof uses disjointness of the images of the summands and the open-immersion pullback criterion. `isPullback_sigmaMap_sigmaDesc` then assembles pullback squares over a common morphism by testing on those summands. `sigmaMap_of_isZariskiLocalAtTarget` transfers target-local properties, and `ker_sigmaMap` identifies the kernel of the coproduct of closed immersions with `I.comap (Sigma.desc q)` when their kernels are the corresponding pullbacks of `I`.

Over a characteristic-zero field, `sigmaTriple` pulls a triple back along the map from a finite coproduct of affine charts that are smooth of the same relative dimension over its ambient. The new ambient is affine and the ideal and boundary are inverse images. `admissibleEmbedding_sigma` assembles admissible embeddings from the chart fibre squares, provided the chart coproduct and its descent map to the original embedded scheme are over the field. Its kernel and compatibility with the structure map follow by restriction to summands.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/SigmaCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
