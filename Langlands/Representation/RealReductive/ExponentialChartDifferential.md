# Differential of exponential charts

`hasMFDerivAt_of_hasDerivAt_toUnits` identifies the tangent of a curve through
the identity of a linear real reductive group with its ambient derivative.
In the identity chart, the coordinate map is the local logarithm followed by
projection onto the real Lie algebra. The logarithm has derivative the
identity at the unit by `hasFDerivAt_expSymm_one`, and the projection fixes the
given Lie algebra velocity. The embedding into the ambient algebra gives
continuity of the curve at the identity.

`groupTangentConjugation_eq_adjoint` differentiates the conjugate of
`t ↦ exp(t X)`. The ambient product rule gives `g X g⁻¹`, which is also the
manifold derivative by the identity chart formula.

`expChartLieEquiv` uses the identity linear map on the chart model. To verify
the bracket, the proof differentiates tangent conjugation in the first
variable along `t ↦ exp(t X)` and evaluates it on `Y`.
`hasDerivAt_groupTangentConjugation` gives the tangent bracket. The ambient
product rule on `exp(t X) Y exp(−t X)` gives `X Y − Y X`. Uniqueness of the
derivative identifies the brackets.
