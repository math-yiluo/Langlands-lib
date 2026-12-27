# Products of paired tables

For a fixed pair of base Levis, a `PairedCut.Table` assigns two systems
of complex ordinary values, indexed by the respective root subsystems
containing the base. `Matches` compares the stable recursions on the
full Levi interval, with the relative lattice index at each Levi. The
`mass` is the first ordinary value at the bottom. It agrees with the
first stable value there by `RootInduction.Cuts.stable_base`.

`product` convolves the two first systems in the first frame and the two
second systems in the transported frame. Each convolution is the
ordinary splitting sum for its own Levi interval, with zero at nodes
admitted by no Levi. To view both sums on the same interval,
`ordinary_right` changes both summation indices by the order isomorphism
of paired Levis and applies `PairedCut.d_iso` to the coefficients.

`matches_product` applies `PairedInterval.matches_union` to the two
ordinary splitting formulas. Here the two disjoint singleton blocks
index the factors. The argument uses the stable kernel comparison at
all intermediate Levis. At the bottom, triangularity forces the two
indices to be bottom and the coefficient to be one. `SplitsOn.bottom`
formalizes this observation and `mass_product` applies it to the first
stable splitting formula.

`Table.peels` supplies the data for cancellation when the whole product
and the second factor match and the second mass is nonzero. Its retained
values are precisely the restrictions of the first table to the rows
of trivial induction. The assertion concerns the algebra of tables.
The identification of the whole product with particular global
integrals requires a separate comparison.
