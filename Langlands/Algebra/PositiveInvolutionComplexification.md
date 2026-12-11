# The conjugate extension of a positive involution

`AlgebraInvolution.conjBaseChange` extends a real algebra involution \(\sigma\)
to a real-linear involution on \(\mathbb C\otimes_{\mathbb R} A\). On pure
tensors it sends \(z\otimes a\) to \(\bar z\otimes\sigma(a)\).
`AlgebraInvolution.conjBaseChange_tmul` gives this formula.

For finite-dimensional \(A\), `AlgebraInvolution.IsPositive.conjBaseChange`
proves that the extended involution is positive for the real trace if
\(\sigma\) is positive. Write \(w=1\otimes x+i\otimes y\). Mathlib's
`LinearMap.trace_tensorProduct'` and `Algebra.trace_complex_apply` give
\(\operatorname{tr}_{\mathbb R}(L_{z\otimes a})
 = 2\operatorname{Re}(z)\operatorname{tr}_{\mathbb R}(L_a)\).
In the expansion of \(L_{\sigma_{\mathbb C}(w)w}\) the mixed terms have
zero real trace, and the two diagonal terms contribute
\(2\operatorname{tr}_{\mathbb R}(L_{\sigma(x)x})+
 2\operatorname{tr}_{\mathbb R}(L_{\sigma(y)y})\).
Both summands are nonnegative, and if \(w\ne0\) at least one is positive.
