# Scalarity for a simple reflection

`simple_normalized_scalar_iff` proves the simple case of the criterion in
Keys (1982), §3, printed p. 399. It uses the limit along one admissible
deformation from `IsNormalizedSelfIntertwiner`.

On the kernel of evaluation at one, the normalized operator evaluated at one
is the product of the reciprocal factor and the convergent integral. When
the reciprocal vanishes, this kernel is invariant. Equivariance then makes
the operator scalar by `scalar_of_eval_kernel`.

Conversely a scalar operator sends the test section to a vector vanishing
at one. The test integrand is continuous, takes values zero and one, and is
one at the identity of the radical. Its integral equals the complex image of
the integral of its norm. This is positive as a real integral by positivity
of Haar measure on nonempty open sets. Thus the reciprocal factor must
vanish, which is exactly `RankOneScalar`.
