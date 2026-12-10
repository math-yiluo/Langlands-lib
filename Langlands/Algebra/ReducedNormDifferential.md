# First-order formula for reduced norm

Let \(A\) be a finite-dimensional central simple algebra over a field \(K\)
and \(R\) a commutative \(K\)-algebra. `reducedTraceBaseChange` is the
\(R\)-linear extension of the reduced trace to \(R\otimes_K A\). It commutes
with coefficient-algebra maps and agrees with matrix trace in every
extended splitting chart. The latter follows from
`algebraMap_reducedTraceLinear` on pure tensors and additivity.

If \(t\in R\) satisfies \(t^2=0\), `reducedNorm_one_add_smul_of_sq_zero`
proves \(\operatorname{Nrd}(1+tX)=1+t\operatorname{Trd}(X)\) for
\(X\in R\otimes_K A\). The proof extends coefficients injectively to
\(L\otimes_K R\), where \(L\) is a splitting field. There the reduced norm is
matrix determinant by `reducedNorm_eq_det`. The first-order determinant
expansion `Matrix.det_one_add_smul` gives the formula since its quadratic
term vanishes.
