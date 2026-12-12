# Unitary covariance of the sum-of-squares resolvent

`SumOfSquares.fromDomainLinear` is the dense linear inclusion of the common
domain of a finite family of operators into its closed joint graph.
When the operators \(X_i\) are skew-symmetric, the inner product on the
image of the inclusion is
\[
  \langle x,y\rangle-\Big\langle x,\sum_i X_i^2 y\Big\rangle .
\]
This follows by applying skew symmetry to each derivative coordinate.

`resolvent_commute_of_sumOfSquares` considers a unitary operator \(U\)
whose restriction maps the common domain bijectively to itself and
intertwines \(\sum_i X_i^2\) there. The inner product formula extends
this restriction to a unitary operator \(V\) on the closed graph.
The first-coordinate map \(J\) intertwines \(U,V\) by density.
Taking inner products shows that \(J^*\) intertwines in the reverse
direction, so \(JJ^*\) commutes with \(U\).
