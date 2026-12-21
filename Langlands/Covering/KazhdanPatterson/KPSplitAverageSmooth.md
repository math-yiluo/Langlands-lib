# Smooth kernels modulo the split centre

`IsKPSplitKernel` describes complex functions on the infinite general
linear group that are smooth in the mixed real and complex matrix chart,
constant under translation by `kpLogScalar`, and supported modulo this
subgroup on a compact set. The last condition asks for a compact set meeting
each orbit on which the function is nonzero.

In positive rank `isKPSplitKernel_average` places the split average of each
smooth compact kernel in this class. Translation invariance comes from the
addition law for the scalar and translation invariance of real Lebesgue
measure. The original closed support meets each nonzero orbit of the average.

The smoothness argument `kpSmooth_height_average` concerns a Lie group and
a continuous family of left multipliers $z(t)$ translating a continuous
height $d$ by $t$. Every invariant derivative of a smooth compact function
is smooth with compact support and commutes with these left translations.
For each such derivative, let $C$ be its closed support. Near a given point,
the heights lie in a compact interval $J$. Thus the integrand is bounded in
absolute value by a constant times the indicator of the compact set
$d(C)-J$. The dominated differentiation theorem of
`SmoothGroupParametricIntegral` gives smoothness. In the application the
height is the log determinant norm divided by the rank.

`IsKPSplitKernel.eq_of_height_zero` uses a scalar translate to reduce equality
to determinant norm one. For `compact_height_mul`, multiply a split kernel
by a compactly supported function of height. If $C$ meets the nonzero orbits
and $J$ is the closed support of the height factor, the product is supported
in the compact image of $C\times J$ under $(g,t)\mapsto z(t-d(g))g$.
These conclusions also use positive rank.
