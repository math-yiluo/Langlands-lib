# Cauchy averages along affine complex lines

`affineLineCircleAverage F v R z` is the Bochner average of `F (z + ζ • v)` over
`|ζ| = |R|`, parameterized by angle as in Mathlib's `Real.circleAverage`.
`continuousOn_affineLineCircleAverage` uses the continuity of parameter-dependent
integrals on the compact angle interval. It applies to an open set of centres in
a locally compact complex normed space when `F` is continuous on a set containing
all the corresponding circles.

Suppose a Banach-valued family `q` has separating continuous linear evaluations.
For each centre, assume that every scalar evaluation of `q` is holomorphic on the
affine disc and continuous on its closure, and agrees on the circle with the
corresponding evaluation of `F`. The scalar Cauchy mean-value identity and
commutation of circle averaging with continuous linear maps give
`eq_affineLineCircleAverage_of_evaluations`. Separation identifies `q` with the
vector average. Consequently `continuousOn_of_affineLineCircle_evaluations`
gives continuity of `q` in the centre. This applies when `F` is a continuous
numerator divided by a scalar denominator that stays nonzero on the circles.

`norm_le_of_affineLineCircle_bound` passes a boundary bound to the centre by the
mean-value identity and the norm inequality for circle averages.
`continuousAt_composition_of_affineLineCircle_bound` applies this bound to a
family of linear functionals. An eventual common bound `C ‖x‖` on the circles
controls the effect of replacing `q z₀` by `q z` at the varying parameter.
Continuity of the functional family evaluated on the fixed vector `q z₀` then
gives continuity of the composite.
