# Linear real reductive groups of split rank at most one

`Langlands.RealReductive.RealReductiveGroup.HasSplitRankAtMostOne R` requires
`R.splitRank 𝔥 ≤ 1` for every Cartan subalgebra `𝔥` of `R.lieAlgebra` that
is stable under the differential of the Cartan involution. In `Cartan`, the split
rank is the dimension of `𝔥 ∩ 𝔭` minus the dimension of the central split
Lie algebra `R.lieSplitComponent`. The predicate is defined for every linear
real reductive group, with no connectedness requirement.

The predicate specializes the Cartan theory in N. R. Wallach, *Real Reductive
Groups I* (1988), §2.3, printed pp. 56–59, in particular the use of `𝔥 ∩ 𝔭`
for a θ-stable Cartan in §2.3.4. The central split dimension is removed by
the Library convention in `RealReductiveGroup.splitRank`. See D14.3 of
[the real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md)
for the use of this bound in the separation of orbital integrals by tempered
characters.
