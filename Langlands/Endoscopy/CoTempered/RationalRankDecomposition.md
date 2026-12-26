# Full terminal duality by restriction rank

This construction organizes the terminal degrees of AGIKMS Appendix B,
§§B.2–B.5, using the category decomposition of Renard, Appendix A.IX,
as defined in `RenardCategoryDecomposition`. In a matching chart with
$n$ simple roots, `rankBlock E i` requires every irreducible subquotient
in the connected chart of the restriction to have cuspidal support
of rank $i$, where $0 \le i \le n$.

`Matches.rankDecomposition` proves the two conditions of the category
decomposition. A common full irreducible subquotient of two blocks would
restrict to a nonzero representation. Any irreducible subquotient of
that restriction in the chart would have both ranks. Uniqueness of the
cardinality of the cuspidal support therefore proves disjointness. The
criterion `iSupIndep_of_no_common_irreducibleSubquotient` now gives
independence of the subrepresentations from `RationalRankParts`, whose
sum is the whole representation by `rankSpace_spans`. The canonical
summation map is bijective and exhibits a coproduct. The vanishing of
maps between different ranks follows by restriction and `rank_hom_zero`.

`Matches.assembled` is the complex-linear additive functor obtained by
taking the finite product of the full signed terminal quotients of the
blocks, using degree $n-i$ on block $i$. On an object of rank $i$ the
projection and block inclusion give `Matches.assembledIso`, natural for
all full maps between objects of that rank. These constructions use the
finite assembly results of `BlockAssembly`. If the original object has
finite length, so does each block as a retract, and restriction to the
normal subgroup of index two preserves finite length. This supplies
`Matches.block_restrictionRank` for applying finite-length comparisons.
