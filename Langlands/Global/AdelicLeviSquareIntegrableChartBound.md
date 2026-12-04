# Pointwise bound for untruncated inducing forms in relative Levi charts

`ArthurTruncation.hasModerateChartBound_of_squareIntegrable` gives a bound for a
square-integrable inducing form evaluated on a chart of `(R ∩ M_Q) \ M_Q`.
The split-direction multiplier is `|a^{ρ_R}|`. In the norm-one torus direction
of `M_R` the result allows exponential growth in the root log size.

The proof uses the local squared evaluation estimate
`StandardParabolicFamily.normOneLeviLocalDerivative` with the empty derivative
list. The translating point in the norm-one group is `n b x`, and the other
right factors lie in a fixed compact set. The compact translate is folded
onto the rational quotient using `exists_lintegral_perturbed_torus_mul_le_siegelModulus`.
To apply that estimate, the proof lifts the relative split point `b` to a
fixed weak chamber for `M_Q`. The roots of `M_R` vanish on its logarithm, and
the remaining simple-root logarithms have the uniform lower bound in the chart
hypotheses. The other torus factor `x` commutes with `b`. Its logarithmic
coordinates are bounded by a constant times the root log size, using the
coroot subspace of `M_R`. Dividing the coordinates by a suitable positive
integer puts the corresponding root and its inverse in a compact box.

The square root of the Siegel modulus at `b` equals the intrinsic half
modulus on `R ∩ M_Q`. The nested half-modulus identity gives the ambient
half modulus because `b` has norm one in `M_Q`. Taking square roots in
the local mass estimate now gives the claimed split-direction multiplier.

This estimate supplies the convergence needed to unfold the partly truncated
pairing in E. Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, 2011, §5.2, printed p. 320. The chart and
height conventions use J. Arthur, *A trace formula for reductive groups I*,
1978, §5, printed pp. 936–937, and §6, printed p. 941.
