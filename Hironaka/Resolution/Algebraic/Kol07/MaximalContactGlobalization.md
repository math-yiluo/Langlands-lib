# The maximal contact classes satisfy the hypotheses of Theorem 105

Module `Hironaka.Resolution.Algebraic.Kol07.MaximalContactGlobalization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`closedUnderSigma_maximalContactClass` closes the class of dimension-n triples of order at most m admitting maximal contact under finite disjoint unions. In `IsSigmaOf.isMaximalContact_sigma`, the ideal of the glued hypersurface is the infimum of the images of the summand hypersurface ideals. It restricts to the given ideal on each summand because the other summands are disjoint. Smoothness and the containment in the maximal-contact ideal are then checked there.

`OrderClass.isPullbackOf` and `HasMaximalContact.isPullbackOf` show that the order bound, dimension and existence of a smooth contact divisor persist along coproducts of open immersions. This uses preservation of order on open sets and commutation of the iterated derivative ideal with smooth pullback.

Over a characteristic-zero field, `hasMaximalContact_of_maxOrd_lt` takes the unit ideal (the empty divisor) when the order is strictly below the mark. `exists_isPullbackOf_maximalContactClass` gives, at every point of a triple in `OrderClass n m`, a local triple covering it: if max-ord I < m, the triple itself along the identity; if max-ord I = m, the local existence of a smooth hypersurface of maximal contact on an open neighbourhood ([Kol07, Theorem 80 (2)]), restricted to an affine open around the point. Together these give `globalizationData_maximalContact`, the cover-existence and finite-coproduct data of Kollár’s Theorem 105, not yet a global blow-up assignment.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/MaximalContactGlobalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
