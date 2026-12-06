# The centers of an order-`m` blow-up sequence lie over the cosupport

Module `Hironaka.Scheme.BlowUpSequence.CentersCosupport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a field `k` of characteristic zero, for `X` smooth of relative dimension `n` and a smooth blow-up sequence of order `m` (`IsOrderSeq`), `le_ord_step_of_le_ord_weakTransformSeq` shows that a point of order at least `m` after one step maps to a point of order at least `m` before it. For one blow-up (`le_ord_blowUpπ_of_le_ord_weakTransform`): over the center, the order condition along the center and upper semicontinuity of the order give the bound; off the center the projection is an isomorphism and the weak transform contains the pulled-back ideal, so its order there is at most that of `I`. Iterating gives `le_ord_stageMap_of_mem_center`: every point of a center maps into the original order-`m` cosupport.

If a flat morphism covers that cosupport in its image, `centersInRange_of_cosupp_le_range` lifts the inclusion to the relevant stages. `eq_of_pullback_eq_of_cosupp_le_range` then detects equality of two ordinary sequences with the same original ideal and order from equality of their raw pullbacks, even if the boundary families differ. `noEmptyCenters_pullback_of_centersInRange` supplies absence of empty centers when the original sequence has none and its centers are covered.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/CentersCosupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
