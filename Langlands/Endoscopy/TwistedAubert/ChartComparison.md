# Comparing the two actions on the compact model

`GLComplex.Columns.HasRowCharts` requires a `RowIntegralChart` for each
whole cell of each support order, using the given self-dual measure in each
inversion coordinate. With a coarse kernel for the column pairing and the
pinned twist, `sortedIntegrals_of_charts` deduces `SortedIntegrals` from this
hypothesis in positive rank.

First `extend_compact` uses the injectivity of compact restriction. Right
translation by a compact group element preserves that restriction's domain,
so it commutes with extension of the parameter. Thus `fixedMap_compact`
follows from equivariance of the original intertwiner. Equivariance of the
two charts now gives `transfer_compact`, identifying evaluation at a compact
point with evaluation at one after translating the original vector.

For a fixed grade, `transfer_fixed` assumes the intertwining identity on
values at one. It evaluates the paired action on the induced piece by
`gradeAt_fixed`. The inverse pinned twist preserves the maximal compact
subgroup by involutivity and `glTwist_mem_maximalCompact`. Applying the
identity at one to this translated input and using the intertwining law of
the twist proves equality of the two sections on the maximal compact.
Parabolic covariance and Iwasawa decomposition then give equality everywhere.
`fixed_identity` writes the resulting identity in the two compact models
by conjugating with the charts.

Finally, for each standard integral in the row direction, `flat_truncations`
supplies simultaneous approximants for the original vector and its transform.
`RowIntegralChart.valueAtOne_fixed` gives precisely the needed hypothesis
at one. The same chart works over the whole line of parameters where the
standard integral exists.
