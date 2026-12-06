# Blow-ups of reduced schemes are reduced; the strict transform of a reduced subscheme is reduced

Module `Hironaka.Scheme.BlowUp.Transform.Reduced`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The instance `isReduced_affineBlowUpAlgebra`: for a reduced ring `R`, the chart ring `R[I/a]` (`affineBlowUpAlgebra I a`) is reduced, since it is a subalgebra of the localization `R_a`. `Scheme.IdealSheafData.blowUp.isReduced`: if `X` is reduced, so is `blowUp I`. Every point lies in the image of a chart `Spec Γ(X, U)[I(U)/a]`, an open immersion, so its stalk is isomorphic to a stalk of a reduced scheme.

`isReduced_strictTransformAlong_subscheme`: for ideal sheaves `D`, `J` on `X` with the closed subscheme `V(J)` reduced, the strict transform of `J` along `blowUpπ D` with respect to `D.comap (blowUpπ D)` cuts out a reduced subscheme. It is isomorphic to the blow-up of `V(J)` along the restriction of `D` (`exists_iso_strictTransform_subscheme`), which is reduced by the previous result. `isReduced_strictTransform_subscheme` states the same for `J.hironakaStrictTransform D`. The hypothesis is that `V(J)` is reduced, not that `X` is.

The file cites [Sta, Tag 0808], [Sta, Tag 080E] and [Kol07, Corollary 22, proof].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Transform/Reduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
