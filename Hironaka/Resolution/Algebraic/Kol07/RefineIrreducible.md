# Refinement of a blow-up sequence to irreducible centers

Module `Hironaka.Resolution.Algebraic.Kol07.RefineIrreducible`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`IsOrderSeq.exists_refineIrreducible` starts with an order-d sequence on a Noetherian scheme smooth of fixed relative dimension over a characteristic-zero field. It produces another order-d sequence for the same ideal and boundary whose centers are regular and irreducible. Its length is the sum of the numbers of generic points of the original centers. An isomorphism of final schemes, compatible with the composite maps to X, identifies the final weak transforms and the final boundaries associated to any initial ideal defining a reduced subscheme.

The induction in `exists_refineIrreducible_aux` allows an initial subdivision of the boundary. Each center is blown up componentwise; the transformed boundary after those blow-ups subdivides the one-step transformed boundary via the final-stage isomorphism (`subdivides_totalTransformSeq_ofCenters_last`). The induction refines the remaining tail, transports it through this isomorphism and concatenates the sequences. Its boundary equality is formulated for ideals equal to the vanishing ideal of their support, which includes reduced initial subschemes. The final comparison is an isomorphism, not stage-by-stage equality. `isOrderSeq_ofCenters'`, `weakTransformSeq_ofCenters_last''`, `isOrderSeq_componentwiseSeq'` and `weakTransformSeq_componentwiseSeq_last'` restate results of other files with the binders reordered.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/RefineIrreducible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
