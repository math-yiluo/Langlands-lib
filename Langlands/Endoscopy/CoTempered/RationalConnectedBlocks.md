# Connected Levi rank blocks and induction

This module treats the connected coefficient category used for the
two supports of a connected parabolic in the setting of AGIKMS,
Appendix B, §§B.2–B.5. The rank is the cardinality of the subset
indexing the cuspidal support.

`connectedPart` uses the subspace from `RationalRankParts` as a
subrepresentation of the connected Levi itself. Intertwining of all
the test maps proves stability. `connectedDecomposition` verifies
Renard's two category decomposition conditions. The subrepresentations
have their designated ranks by `rank_of_range_le`. A common irreducible
subquotient pulls back to a common irreducible in the chart, forcing
equality of ranks by `series_card_eq`. Thus these subspaces are
independent. They span by `rankSpace_spans`, so direct summation
exhibits a coproduct. `rank_hom_zero` supplies the vanishing of maps
between different ranks.

`OppositeParabolicData.inductionRank_of_rank` takes a finite-length
coefficient of a single rank in arbitrary coordinates for the Levi.
It proves the rank condition on standard normalized induction in the
ambient connected chart. The proof compares this induction with the
canonical standard induction by `inductionChartIso` and the units and
counits of the pullback equivalences. `rationalStandardInduction_finiteRank`
gives the rank there. Transport of irreducible subquotients along the
comparison establishes the result in the original coordinates.
