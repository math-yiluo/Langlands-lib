# Coarse and ordered induction in stages

Let \(D\) be an outer block shape, let \(S\) refine it, and let \(C_{ij}\)
be the inner inducing representations obtained by applying the prescribed
determinant twists. The coarse induction in stages treats the inner
inductions as outer factors with an additional outer parameter of zero.
An ordered model may present the flattened shape and inducing family by
equal data and identify each inner induction with an equivalent representation.

`coarseStagesOrderedCast` transports a flat section of the coarse model
to the equal ordered data. The equality
`coarseStagesOrderedCast_coarseStagesEquiv` expresses the resulting map
as the product of the zero-twist equivalences followed by the ordered
induction in stages map with canonical inner identifications.
`coarseStagesOrderedCast_coarseStagesEquiv_withFactors` allows an
additional equivalence in each outer factor.

The proof uses the heterogeneous comparison in
`OrderedFlattenedInductionComparison` for the determinant-twisted inner
family. For the additional factor equivalences,
`orderedNestedToFlatWithFactors_precomp` uses composition of normalized
product maps. In each factor the new equivalence is canceled by its
inverse inside the ordered flattening map.
