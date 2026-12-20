# Reduction to ordinary terms with a common lift

`RegularLieTower.aligned_exists` starts from a tame representative of the
parameter. The orbit equality gives a Levi Weyl element taking this point to
the point of the tower. `ToralChart.align` transports the character chart by
that element. The inverse dual character map, composed with the two perfect
pairings, gives the cocharacter chart. The torus splits over the separable
closure, so its character and cocharacter lattices do pair perfectly.

`RegularLieTower.compactRatio_eq_of_matches` multiplies two equalities.
`regularChartCompact` gives equality of the indices of the positive subgroups
in the maximal compact subgroups. `RegularLieTower.mass_eq` gives equality of
the positive subgroup masses.

`regularFacet` uses `RegularParameter.Matches.common_lift` to apply the chart
construction on each side with the same toral label. The existence of the two
families of measures follows separately from `exists_reductionMeasures`. For
any two charts with a common label, `labelLatticeAction` supplies both
reconstructions needed by `LabelledChart.projection_eq_iff`. This gives common
fibres of the projections and hence a bijection of ordinary indices by
`IsOrdinaryIndex.equiv` at every related pair of terms. Choose a lift of each
class on the first side. Its projection on the second side gives exactly the
corresponding class. Apply the assumed equality of individual facet terms
there and substitute the common compact ratio. This yields `ComparedAtFacet`.

`regularFacet` declares its universe parameters explicitly, in the order in
which `RegularFacetStatement` lists them.
