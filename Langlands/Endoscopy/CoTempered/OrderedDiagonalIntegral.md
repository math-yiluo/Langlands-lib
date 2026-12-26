# Standard integrals from relative-root order comparisons

For a change of order in AGIKMS, Theorem 6.5.1, Steps 1 and 2,
`Mixed.OrderedDiagonalBlocks.integral` restricts a standard integral
to a `Mixed.DiagramStep`. It uses the sign-to-order implications of
[ordered diagonal blocks](OrderedDiagonalBlocks.md).

[`Mixed.Valuations.pointSeries`](DiagonalIntegral.md) uses the parabolic point subgroup,
its Levi and unipotent radical, the chosen compact subgroup and the
specified smooth Levi representation. Its characters come from the
indexed rational characters of the Levi via `Valuations.rational`.
The target series can use a different parabolic. The supplied Weyl
change includes the identifications of the inducing representations.
Its pulled-back parabolic and radical must agree with those of the
second root presentation.

`Mixed.OrderedDiagonalBlocks.integral` constructs `Series.IntegralData` for
this pair. After substitution of the two subgroup equalities,
`rationalRegion` gives an open root cone with full convergence and
compact rationality. Pull back that cone to the chosen norm list.
For every direction strictly separating all crossings,
`OrderedDiagonalBlocks.strict` verifies the root inequalities.
`TemperedIntegral.eventually_region` puts every sufficiently large
integer multiple of this direction plus any one fixed shift in the
same cone. The direction from the diagram step and shift zero give
a point in this region. The entire twists allow its intersection with
the nonzero locus of the chosen scalar denominator, using the argument
of `Series.EntireTwists.meets`.

`integral_chamber` gives `RayChamber` for the actual integral. Its
parameter domain is exactly the intersection of this open region and
the denominator condition. Only the open region before the intersection
is asserted to contain all the shifted rays eventually.

`integral_change`, `integral_measure`, `integral_scalar` and
`integral_nonzero` record that the Weyl change is unchanged, each
integral uses the given quotient measure, and the scalar at a
character $w$ in the resulting region is $n(w)/d(w)$ with $d(w)\ne0$.
These facts refer to the initial domain. Regularity of the continued
operator at the marked parameter needs a separate argument. The
root presentations, diagonal block data, admissibility and finite
length, compatible measures and scalar functions are inputs here.
