# The adjoint criterion for integral exponentials

Under the field, group, model and bound hypotheses of
`HyperspecialExponentialStatement`, suppose \(X\) is topologically nilpotent
and \((X,g)\) satisfies the exponential graph. Write \(\Lambda\) for the
model's Lie lattice. `IntegralExponential.bracket_iff_integral` proves
\[
  [X,\Lambda]\subseteq\Lambda
  \quad\Longleftrightarrow\quad g\in M(\mathcal O_F).
\]

Choose the coordinates from `IntegralExponential.exists_coordinates`. The
bracket condition says that the matrix of \(\operatorname{ad}(X)\) has
integral entries. The graph hypotheses apply to this adjoint
representation, and the dimension bound gives the required inequality for
the matrix criterion `IntegralExponential.integral_iff`. Thus the bracket
condition is equivalent to integrality of the matrices of
\(\operatorname{Ad}(g)\) and its inverse.

Integral points and their inverses have integral adjoint matrices by
`integral_adjoint_of_mem`. Conversely `mem_normKernel` supplies unit values
for all rational characters, so the two matrix conditions imply integrality
of \(g\) by `mem_integralPoints`.
