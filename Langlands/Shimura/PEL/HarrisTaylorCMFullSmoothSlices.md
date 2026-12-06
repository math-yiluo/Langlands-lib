# Slices of fixed-level smooth Harris CM functions

For a small level \(U\), `cmHarrisFullLevelFunctions` is the subspace of
rationally invariant smooth functions fixed by the ordinary compact open
subgroup of \(U\). The functions are invariant under left translation by
rational points and under right translation by that compact open subgroup.
`cmHarrisFullLevelFunctionMk` constructs a member of this subspace from a
smooth function with both invariances.

For a real frame \(t\) and a finite adelic point \(g\), the slice sends a
function \(f\) to \(u\mapsto f(tj(u),g)\), where \(j\) is the inclusion of the
real norm-one group. `cmHarrisFullSliceRestriction` uses the smooth quotient
by the trivial subgroup as its codomain. In a norm-one exponential chart,
the real coordinates of \(t j(\exp(Y)x)\) are smooth in \(Y\). Composing
these coordinates with a local smooth extension of \(f\) proves smoothness
in the chart.

`cmHarrisFullSliceIntertwiner` intertwines the compact and complex Lie
actions restricted along `actualUnitaryPairInclusion`. The compact
identity follows by writing right translation before and after slicing.
For a real norm-one Lie direction the right derivatives use the same
exponential curve, transported by \(j\). Additivity and complex linearity
give the identity in the complexified Lie algebra.

The exponential-chart argument and the derivative comparison specialize
the construction in `HarrisTaylorCMSliceRestriction` to the fixed vectors
in `SimilitudeRationalSmoothFunctions`.
