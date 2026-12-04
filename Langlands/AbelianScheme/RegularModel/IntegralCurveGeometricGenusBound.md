# The constant-field bound for geometric genus

For a proper integral curve over \(k\), write \(\kappa\) for its finite field
of global functions. The arithmetic genus over \(k\) is the genus over \(\kappa\)
multiplied by \([\kappa:k]\). After scalar extension to an algebraic closure
\(L\), the first cohomology dimension of the reduced curve is bounded by the
same genus over \(\kappa\) multiplied by the dimension of
\((L\otimes_k\kappa)_{\mathrm{red}}\).

`curveGeometricGenus_le_and_lt_of_reduced_baseChange_bound` deduces the
geometric-genus bound from these dimensions and the normalization inequality.
When the constant field is inseparable, reduction strictly lowers the scalar
dimension. If the original first cohomology is nonzero, the genus over
\(\kappa\) is positive as well, so multiplication preserves strictness.
This is the comparison used in
[Stacks Project, Semistable Reduction, Lemma 11.10](https://stacks.math.columbia.edu/tag/0CEE).
