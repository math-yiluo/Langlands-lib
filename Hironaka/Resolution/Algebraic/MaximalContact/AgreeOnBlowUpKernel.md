# The one-step descent of agreement through a blow-up

Module `Hironaka.Resolution.Algebraic.MaximalContact.AgreeOnBlowUpKernel`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Suppose two morphisms f and g have the same pullback J of a center ideal C and agree on V(M), where M ⊆ J. Then `agreeOn_blowUpMap` says that their lifts from the blow-up of J to the blow-up of C agree on the closed subscheme defined by the mark-one transform of M. The second lift is transported along the equality of the pulled-back center ideals.

At a point of this transformed closed subscheme, `exists_affineOpens_eq_comp` compares the lifts on a common affine ratio chart. A chart denominator is chosen whose pullback generates the exceptional ideal at the source point. The change in its pullback is the exceptional equation times an element of the transformed ideal, so the other denominator differs by a unit near the point. For a chart ratio the two products with the denominators differ by the original defect; canceling the exceptional nonzerodivisor puts the defect of the ratios in the transformed ideal. The base sections and these ratios generate the chart ring, so the restrictions agree. Agreement is local on the source of the restrictions.

`step_agreeOn` adds flatness and assumes the support of each original center is contained in the image of its corresponding morphism. It first descends equality of the two centers from equality of their pullbacks and then applies the lift comparison to that common center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/AgreeOnBlowUpKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
