# Coherent realization and comparison for lisse reduction systems

`Langlands.Geometry.LambdaAdicRealization.coherentComparison` proves
`CoherentComparisonStatement`. Over an algebraic closure of a finite field, fix
a coefficient presentation as in that statement. Assume that inverse image
preserves lisse systems, that the level units are isomorphisms and that the
ambient realization is bounded constructible.

The proof applies `coherentComparisonReduction` to four results. First,
`canonicalPullbackIsIso` lets the reduction take the canonical pullback map
as the forward map of an isomorphism. `canonicalPullbackCoherent` supplies
the identity and composition laws for these maps. This gives realization
data whose pullback maps are canonical by construction.

Consequently `canonicalCohomologyComparison` and `canonicalStalkComparison`
apply to the same realization data. On proper schemes the cohomology
comparison respects proper pullbacks, endomorphisms and finite geometric
torsor traces. At geometric points the comparison of the scalar-extended
stalk limit with the degree-zero derived stalk respects pullback. The
reduction combines these isomorphisms and compatibilities into a single
`CohomologyStalkComparison`.
