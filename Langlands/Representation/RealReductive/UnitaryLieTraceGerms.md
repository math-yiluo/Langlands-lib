# Negative-trace differentiation on ambient smooth germs

`unitaryLieTraceLaplacianGerm` forms the quadratic operator on smooth
germs using the directions and weights of `unitaryLieTraceContraction`.
On a smooth representative it applies `unitaryLieTraceLaplacian`. The
proof identifies each repeated directional derivative with evaluation
of the Hessian on two copies of that direction. This computation
requires only \(C^2\) regularity in a neighborhood. The same Hessian
description gives local smoothness and preserves conjugation invariance
by the chain rule and invariance of the trace contraction.

`unitaryLieTraceGradient` contracts a real covector against the same
weighted directions. Pairing the resulting vector with a signature-skew
matrix \(X\) under the negative real trace form recovers the original
covector evaluated at \(X\). The proof uses symmetry of the trace form
and expands the trace reconstruction of \(X\).

Every matrix \(X\) in `unitaryLiePositiveCone` is signature-skew.
Hermitian symmetry of \(-\mathrm{i}JX\) gives \(X^*J=-JX\).
Multiplication by \(J\), using \(J^2=1\), gives \(JX^*J=-X\).
