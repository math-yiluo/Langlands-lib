# Rank on restriction of the two full inductions

These lemmas transfer the rational fixed-rank calculation to the full
representations in the opposite-induction comparison of AGIKMS Appendix B.

Let $P,Q$ have the common Levi $M$ in `OppositeChart`, with $Q$ opposite
to $P$ in the rational coordinates. Suppose the full coefficient $A$ has
finite length and rank $t$ **on restriction** to the connected Levi.
`rank_le` shows that if $A$ is nonzero then $t$ is at most the size of
the retained subset. Indeed this size counts the Levi simple roots by
`levi_card`, and `rationalAubertRank_zero_of_lt` makes the restricted
carrier subsingleton above that bound.

When the distinguished involution belongs to $M$, both $i_Q A$ and
$i_P A$ have finite length and rank $t$ on restriction. No irreducibility
or fixed association class is required. `restrictionRank_iff_chart`
uses pullback and its inverse to express the hypothesis in rational
coordinates. For each induction `stableChartIso` identifies the restriction
in these coordinates with the corresponding connected induction.
`oppositeRestrictionRank` and `standardRestrictionRank` apply the two
connected finite-rank theorems and carry the conclusions back along
these isomorphisms.

Given a matching ambient terminal family and an isomorphism from its
degree $|\Delta|-t$ terminal object on $i_Q A$, `oppositeComparison`
packages the isomorphism as a `FullComparison`. The rank proof comes
from the coefficient alone via `oppositeRestrictionRank`.
