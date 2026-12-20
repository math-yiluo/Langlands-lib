# Rank-one transforms as quotients of entire functions

The real `angleTransformAtZero` and the complex `polynomialTransform` are the
scalar integrals appearing in `SingletonAdjacentIntegral`. This module
proves `HasStripQuotientExtension` for the real transform of a
trigonometric polynomial and the complex transform of a polynomial with
the specified central sign on the compact chart. The resulting
expressions agree with the integrals for sufficiently large real part.
Both entire functions in each quotient have exponential growth on
vertical strips.

## Real chart

At exponent $d=-(u+m+1)/2$ the odd moments vanish. For degree $2j$,
`RealRankOneMoments.moment_even_mul_Gamma` gives the moment as

$$
\Gamma(j+1/2)\,\Gamma((u+m-2j)/2)\,\Gamma((u+m+1)/2)^{-1}
$$

when $\Re u>2j$. The last Gamma function is then nonzero. The quotient
estimates for Gamma, its reciprocal, and affine changes of variable
apply. In the binomial integral the degrees run from zero through $m$,
so all terms are integrable for $\Re u>0$. The cotangent substitution
identifies the integral with a Fourier mode for the choice of constant
$i$ or $-i$ determined by the sign of the frequency. Summing the modes
with their Fourier coefficients proves `angleTransformAtZero_extension`.

## Complex chart

Angular integration kills the off-diagonal moments. At $d=-u-1-m/2$,
`ComplexRankOneMoments.moment_diag_mul_Gamma` gives the diagonal moment
of bidegree $(p,p)$ as

$$
\pi\,\Gamma(p+1)\,\Gamma(u+m/2-p)\,\Gamma(u+1+m/2)^{-1}
$$

for $\Re u>p$. The chart expansion in `ComplexRankOneChart` expresses
the integrand with the given parity as a sum of monomials with
$p+q\le m$. This bound gives the integrability needed for termwise
integration. The finite sum of the resulting moment expressions yields
`polynomialTransform_extension`.
