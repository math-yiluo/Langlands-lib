# Cauchy integrals with a complex spectral parameter

`complexSpectralCauchyIntegral` integrates \(g(x)/(z-p(x))\) for a
measurable complex parameter \(p\) and an integrable complex density \(g\).
If \(\operatorname{Re} p(x)\le B\) almost everywhere, the integral is
holomorphic on \(\operatorname{Re} z>B\).

The proof uses \(\operatorname{Re}(z-p(x))\le |z-p(x)|\).
`integrable_complexSpectralCauchyIntegrand` bounds the integrand by
\(|g(x)|/(\operatorname{Re} z-B)\). Around each point \(z\) of the
half-plane, the proof takes a smaller half-plane on which the real gap
exceeds \((\operatorname{Re} z-B)/2\) almost everywhere. The square of
the reciprocal of this lower bound, multiplied by \(|g(x)|\), bounds the
complex derivative. Differentiation under the integral then gives
`differentiableOn_complexSpectralCauchyIntegral`.

This estimate is the analytic step in Langlands, *On the Functional
Equations Satisfied by Eisenstein Series*, §7, in the argument following
formulas (7.w) and (7.x). A quadratic parameter has an upper bound on its
real part along the truncated contour errors.
