# Lie group charts on the covered maximal compact subgroup

The preimage \(\widetilde K\) of the maximal compact subgroup \(K\) of a real
reductive group under a finite central covering homomorphism has Lie group
charts modelled on `R.compactLieAlgebra`. The construction uses the same
exponential charts on the linear realization of \(K\) that underlie
`RealReductiveGroup.compactChartedSpace`.

The map `coverCompactToUnits` composes the restriction of the covering
homomorphism with the homeomorphism of \(K\) onto its image in the units.
Both factors are local homeomorphisms. `coverCompactChartedSpace` lifts the
exponential charts of that image. Its smooth multiplication and inversion
follow from `MonoidHom.lieGroup_liftedChartedSpace`.

`contMDiff_compactOneParameter` proves smoothness of the lifted compact
one-parameter subgroups. Each curve is continuous and projects in the linear
realization to the exponential of the corresponding line through zero in the
compact Lie algebra. The smoothness criterion for maps to a lifted charted
space then applies.
