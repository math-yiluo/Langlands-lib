# The analytic differential of the reduced norm

The reduced norm of a finite-dimensional central simple algebra is a
polynomial law. Over a normed coefficient algebra \(R\), the derivative
with respect to a normed scalar field \(F\) at the identity is the
extended reduced trace, viewed as an \(F\)-linear map.

The proof uses the reduced norm coordinate polynomial. Induction on
polynomials identifies its Fréchet derivative with the epsilon
coefficient of evaluation on dual numbers. The square-zero formula
`reducedNorm_one_add_smul_of_sq_zero` computes that coefficient.

Over an ultrametric field \(F\) in which some nonzero natural number
has norm less than one, `reducedNorm_exp_eventually` applies
`ExponentialMultiplicative` to the reduced norm homomorphism. It
identifies the reduced norm of a small exponential with the
exponential of its reduced trace.
