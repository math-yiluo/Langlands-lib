# Natural comparisons for the assembled full terminal functor

This is a functorial consequence of the category decomposition in
`RationalRankDecomposition` and the fixed-rank comparison in
`RationalTerminalRank`. It addresses the passage between the connected
and full constructions of AGIKMS, Appendix B, §§B.2–B.5.

`glueComparisons` takes two additive functors, a finite category
decomposition, and a comparison on each of a collection of full
subcategories. It suffices for each subcategory to contain the
corresponding blocks of the objects under consideration. Naturality
on the block maps allows `SmoothRep.glueBlockIsos` to sum these
comparisons using the block projections and inclusions.

`Matches.assembledOn` evaluates the assembled functor on a family of
a single rank. On a full rank block, apply this evaluation, the
restriction isomorphism for the signed quotient and the connected
rank comparison. Gluing gives `Matches.assembledRestriction`, a
natural isomorphism between restriction after assembled duality and
ordinary rational Aubert duality after restriction. This holds on all
smooth objects, with every full intertwiner as a morphism.

`Matches.assembledInduction` treats a pair of additive functors $I,J$
from the full Levi category to the ambient one. Assume that $I$ carries
each finite restriction rank into its specified ambient rank and that
the corresponding terminal comparison is natural at each rank. Then
on all finite-length coefficients, applying $I$ followed by assembled
duality is naturally isomorphic to applying assembled Levi duality
followed by $J$. The proof evaluates both assembled functors at each
rank, uses the given comparison, and glues. The rank hypotheses hold
on the coefficient blocks by `Matches.block_restrictionRank`.
The hypotheses allow $J$ to incorporate a fixed character twist.
