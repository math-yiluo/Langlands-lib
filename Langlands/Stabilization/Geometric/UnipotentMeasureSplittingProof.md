# Comparing tensor evaluations and adjoint restriction

`unipotentMeasureSplitting` proves `UnipotentMeasureSplittingStatement`.
The notation is that of the statement page: $O_y$ is the orbital integral
of $y$, $q_y$ its basis ratio, $e$ its original orbital label, $k$ its
added class and $\sigma_k$ the normalized orbital integral on the added
factor.

The lemma `SplitLifts.value_tensor` uses `pair_orbital` in the product evaluation
`pair_apply`. Only the product label contributes. The factorization of
the enlarged class and the ratio identity then give
$$
O_y(f\otimes t)=q_y\sigma_k(t)D_V(e,f)
$$
where $D_V(e,\cdot)$ is the normalized basis distribution for the original
orbital label.

`unipotentMeasureSplitting` applies `unipotentMeasureCoordinates` to the
weights $\rho a_x$. In the ambient group the original unipotent label has
part $p$ by uniqueness of the identity part. The tensor formula identifies
the desired vector as the basis vector at that label multiplied by
$q_y\sigma_k(u)$. The representation of this vector has the single
coordinate in the statement.

For a proper Levi take $d=q_y R I.\mathrm{ind}\Gamma(e,p)$. On a test and
its constant term, the evaluation law for induction collapses to the term
at $p$ by the assumed support condition. The tensor formula therefore
gives $R O_y(g\otimes t)=d(f)\sigma_k(t)$. Every test has a constant term,
so cancellation of $\sigma_k(t)$ proves that the test comparison is
equivalent to pointwise equality with $d$. Its coordinates are read off
from the definition of adjoint restriction. Neither $R$ nor $\rho$ is
cancelled.
