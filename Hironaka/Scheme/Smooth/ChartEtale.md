# The chart functions are étale coordinates

Module `Hironaka.Scheme.Smooth.ChartEtale`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let E be adapted étale coordinates on an affine open U, and j one of the first r coordinates. The j-th blow-up chart uses as coordinate functions the ratios vᵢ/vⱼ for center indices i distinct from j, and the original images of vᵢ for the other indices. The theorem `etale_aeval_chartCoordinates` shows that evaluation at this list is an étale ring map from the polynomial ring in n variables over k to the blow-up chart ring.

The map from the affine-space model chart ring is étale by flat base change of the chart algebra and stability of étale maps under base change (`etale_baseChangeHom_centerIdeal`). The model chart is itself a polynomial ring. The identity `aeval_chartCoordinates_eq` identifies the map on this polynomial presentation by matching scalars and generators, giving the étale evaluation formula. The ratios denote chart-algebra elements, not a requirement that vⱼ be invertible in Γ(X,U).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/ChartEtale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
