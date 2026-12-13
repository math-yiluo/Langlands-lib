# Vanishing of cusp forms without compact Cartan subalgebras

`Langlands.RealReductive.CuspidalVanishingStatement` isolates the first
conclusion of `CuspidalIdentityLimitStatement`. For a real reductive group
of inner type with $G={}^0G$, if there is no compact Cartan subalgebra then
every `IsFullGroupCuspForm` vanishes pointwise on $G$. This uses the
Schwartz condition and the translated constant terms in `CuspidalCartanMoment`.
There is no connectedness hypothesis.

The source is Wallach, *Real Reductive Groups I* (1988), §7.6.1,
printed pp. 254–255, first assertion, with its proof in §7.6.6, p. 257.
The book phrases the hypothesis using compact Cartan subgroups. The Lean
formulation follows `CuspidalIdentityLimitStatement` in testing the
existence of their Cartan algebras inside the compact part of the Lie
algebra. It separates vanishing from the derivative formula, which
requires a choice of positive roots and normalization.
