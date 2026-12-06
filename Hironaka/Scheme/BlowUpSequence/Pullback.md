# Pullback of a blow-up sequence along a morphism: the stage lifts

Module `Hironaka.Scheme.BlowUpSequence.Pullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a blow-up sequence S on X and a map h : Y → X, `pullbackStageHom` gives the maps from the stages of the pulled-back sequence to those of S. It starts with h and recurses by the induced map of blow-ups. The stages and centers are indexed by transport along the unchanged length. The identities `pullbackStageHom_stageMap`, `center_pullback`, `step_pullback` and `exceptionalAt_pullback` describe the maps to X, inverse images of the center ideals, commuting step squares and inverse images of the exceptional ideals, respectively.

For flat h, `isPullback_pullbackStageHom` identifies each stage with the fiber product over X, by pasting the flat one-step blow-up squares. The lifts inherit flatness, smoothness or the open immersion property when h has that property; `range_pullbackStageHom` computes their point images. The identities `pullback_comp` and `pullback_id` follow by induction using the universal property of the blow-up.

The hypothesis `CentersInRange` requires each center support to lie in the image of its stage lift. By `pullback_injective`, two sequences satisfying this condition for the same flat h are equal if their pullbacks coincide. The proof recovers each center via injectivity of flat inverse image on ideals supported in the image, then proceeds on the tails. Surjective flat h covers all centers. The stage commutativity statements themselves do not require flatness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
