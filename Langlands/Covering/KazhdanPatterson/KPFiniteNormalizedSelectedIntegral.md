# Finite normalized values in selected coordinates

Let \(z=n(\nu_i-\nu_{i+1})\) be the simple-root parameter and let
\(D_v(z)=1-\operatorname{coeff}(\chi,v,z)\) be the reciprocal finite Euler
factor. The local normalized scalar value divides the canonical regularized
scalar continuation by \(D_v(z+1)\). If the absolute value of \(\chi\) is the
idele norm to the power \(\beta\), the evaluation of this normalized family
on a fixed flat section is holomorphic where \(-1<\beta+\operatorname{Re}z\).

`kpFiniteNormalizedSelectedIntegral` compares this value with the selected
adelic kernel at a finite place. The untwisted slice is given as the scalar
value of a local vector, and its central character agrees with the restricted
adelic character. Where \(0<\beta+\operatorname{Re}z\), the selected kernel
is measurable and integrable, and its integral multiplied by
\(D_v(z)/D_v(z+1)\) is the local normalized value. The canonical family uses
the transport of the selected additive Haar measure to the Hilbert completion.

The proof uses the norm bound on the twisted root character to enter the
local convergence chamber. The finite height twist then identifies the two
kernels, and `kpFiniteSelectedLocalIntegral` transfers integrability and the
integral along the completion equivalence. The simple-reflection integral
formula for the canonical family supplies the regularizing Tate factor.
`kpFiniteTwistedTateDenominators` identifies it with \(D_v(z)\). For
holomorphy, `kpCanonicalFlatScalarContinuation` gives a differentiable
numerator on each fixed flat vector, and positivity of the shifted absolute
exponent gives a nonvanishing denominator on the stated half-space.
