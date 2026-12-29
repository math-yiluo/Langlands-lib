# Lie brackets and geometric depth

For a chart \(C\) normalized by words, assume the Waldspurger prime bound
and the corresponding bound on the rank of the character lattice.
`SubsystemMotion.splitBound_lie` shows that the bracket of two geometric
vectors satisfying the split bounds at depths \(d,e\) satisfies the bound
at \(d+e\), at any rational apartment point \(v\).

The proof uses the structure constants compared in `FacetSplitChartRelations`.
The split model from `splitModelGood_of_pieces` has the same integral constants
as \(C\). In an opposite pair the coefficient of the coroot is nonzero in
the algebraic closure of the residue field by
`exists_bracket_normalized_opposite`. For a root sum, `SplitChart.raw_lie_ne_zero`
gives the analogous nonvanishing, using the opposite-pair relations and
`five_le_of_good`. The valuation of each such integer in the separable
closure is therefore zero by `FieldFrame.ord_natCast` and compatibility of
the extended valuation with the base field. The two resulting formulas are
`unit_opposite` and `unit_triple`.

The toral part is abelian and its bracket with the vector of root \(a\)
is multiplication by evaluation at \(a\), by `PinnedOrbit.toral_bracket`.
The bracket of two root vectors has the sum of their torus weights. When
the sum is nonzero and absent from the root set, its weight space is zero.
These identities pass to the chart through base change and conjugation.

The coroot tangent has depth at least zero because its evaluations are
integers. Its evaluation at the corresponding root is \(2\), a unit under
the hypotheses, so its depth is exactly zero. Consequently the bracket
of the unscaled root vectors for \(a,b\) has depth at least \(v(a)+v(b)\)
in all cases. The proof expands each input into its toral component and
its sum of root coordinates. Bilinearity, `FixesRational.splitBound_smul`
and closure under finite sums then give the claimed bound.
