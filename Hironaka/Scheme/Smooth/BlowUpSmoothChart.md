# The blow-up of a chart of étale coordinates

Module `Hironaka.Scheme.Smooth.BlowUpSmoothChart`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The affine blow-up of a ring ideal satisfies the universal property `affineBlowUp.isBlowUp`, using invertibility of the exceptional ideal and existence and uniqueness of admissible lifts. Uniqueness identifies the glued blow-up of affine space along the coordinate subspace with its affine Rees model (`exists_iso_blowUp_coordinateSubspace`). Transporting the smoothness of the affine model (`smoothOfRelativeDimension_modelBlowUp`, proved elsewhere) along this isomorphism gives `smoothOfRelativeDimension_blowUpπ_coordinateSubspace`: B_L 𝔸ⁿ_k → Spec k is smooth of relative dimension n.

For adapted étale coordinates E on U, the restricted center ideal is the pullback of the coordinate subspace. Since the chart morphism is étale and therefore flat, `exists_isPullback_blowUp` exhibits the blow-up on U as the base change of the model blow-up. Its map to the model blow-up is étale by stability under base change. The identity `toAffineSpace_comp_structure` identifies the structure maps to the field, so composing the étale map with the smooth model gives `smoothOfRelativeDimension_blowUpπ_comap` of relative dimension n.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/BlowUpSmoothChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
