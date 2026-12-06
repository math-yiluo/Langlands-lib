# The dictionary, part I: orders, the component family, and clause (ii) of Main Theorem II

Module `Hironaka.Scheme.Snc.DictionaryOrder`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`isGreatest_range_ord_iff`: d is the greatest value of the order function of J iff `maxOrd J = d` and some point has order d; the supremum `maxOrd` alone need not be attained. On a Noetherian scheme, `support_componentFamily` recovers the support of an ideal sheaf E from its irreducible component family, using a generic point specializing to each point of the support. Hence the reduced union of that family is the radical of E (`unionIdeal_componentFamily`), and it is E itself when the closed subscheme of E is reduced (`unionIdeal_componentFamily_of_isReduced`), since such an ideal is radical on every affine open (`radical_eq_self_of_isReduced_subscheme`).

Over a perfect field, `IsSmooth.stageMap_smoothOfRelativeDimension` says that every stage of a blow-up sequence with smooth centers over X smooth of relative dimension n is again smooth of relative dimension n. Now let k have characteristic zero, X be smooth of relative dimension n, the sequence be a smooth blow-up sequence of order d for (X, J, F) (`IsOrderSeq`), and `maxOrd J = d`. Then every weak transform has maximal order at most d (`IsOrderSeq.maxOrd_weakTransformSeq_le`), via the bound for sequences of order at least d and the agreement of marked and weak transforms. At a stage whose center is nonempty, the maximal order is exactly d (`IsOrderSeq.maxOrd_weakTransformSeq_eq`), because a generic point of the center has order d. At every point of a center the order is at least d (`IsOrderSeq.le_ord_of_mem_center`, without the hypothesis on `maxOrd J`), since the order can only increase under specialization from a generic point of the center; with that hypothesis it equals d (`IsOrderSeq.ord_eq_of_mem_center`). Nothing is said about the maximal order at a stage whose center is empty beyond the upper bound.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/DictionaryOrder.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
