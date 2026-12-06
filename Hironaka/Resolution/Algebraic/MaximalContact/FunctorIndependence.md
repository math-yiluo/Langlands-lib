# The blow-up sequence functor does not depend on the hypersurface of maximal contact

Module `Hironaka.Resolution.Algebraic.MaximalContact.FunctorIndependence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`functor_independent_of_maximalContact` ([Kol07, Theorem 103, Step 2.3]) concerns an order-m assignment `B` (an `OrderSeqAssignment`) on a class `Dom` of characteristic-zero triples, commuting with smooth morphisms. Let T = (X, I, E + H) be in `Dom`, with E + H′ simple normal crossing and (X, I, E + H′) in `Dom`. If m ≥ 1, I is MC-invariant and H, H′ are both of maximal contact for (I, m) (`IsMaximalContact`), then B gives the same blow-up sequence on the two triples. `Dom` must be closed under pullback along étale maps over k whose image contains the m-cosupport {x : m ≤ ord_x I} and whose source is quasi-compact, separated and smooth of some relative dimension over k; `ClosedUnderEtalePullbackOverCosupp` names this condition, and `functor_independent_of_maximalContact_of_closed` is the theorem with it by name.

The proof takes an affine étale equivalence between (X, I, E + H) and (X, I, E + H′) (Theorem 92, `exists_etaleEquiv_isAffine`). The closure condition puts both pulled-back triples in `Dom`, so `etaleEquivSeq_of_functor` makes the two output sequences étale equivalent, and Theorem 97 (`eq_of_etaleEquivSeq`) turns this into equality.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/FunctorIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
