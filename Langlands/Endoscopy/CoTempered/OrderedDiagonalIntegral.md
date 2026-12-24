# Standard integrals from relative-root order comparisons

For a change of order in AGIKMS, Theorem 6.5.1, Steps 1 and 2,
`Mixed.OrderedDiagonalBlocks.integral` specializes `Series.WeylChange.fromOpen`
to a `Mixed.DiagramStep`. The hypotheses on the two cocharacters are the
sign-to-order implications of [ordered diagonal blocks](OrderedDiagonalBlocks.md),
not the numerical weight equalities of `DiagonalBlocks`.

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
`OrderedDiagonalBlocks.region` gives a strict ray eventually contained in an
open region of convergence and compact rationality. Using shift zero
supplies a point of the parameter space in this region. The twists
are entire, so `fromOpen` can further intersect the region with the
nonzero locus of a specified regular denominator. This uses one
nonvanishing value on the parameter space, which can occur outside
the original region.

`integral_change`, `integral_measure`, `integral_scalar` and
`integral_nonzero` record that the Weyl change is unchanged, each
integral uses the given quotient measure, and the scalar at a
character $w$ in the resulting region is $n(w)/d(w)$ with $d(w)\ne0$.
These facts refer to the initial domain. Regularity of the continued
operator at the marked parameter needs a separate argument. The
root presentations, diagonal block data, admissibility and finite
length, compatible measures and scalar functions are inputs here.
