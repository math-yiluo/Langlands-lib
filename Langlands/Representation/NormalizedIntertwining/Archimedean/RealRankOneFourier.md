# Continuation of real rank-one Fourier integrals

The kernel along a two-plane rotation has Fourier integrand
\(\sin(\theta)^{u-1}\exp(ik\theta)\) on \(0<\theta<\pi\), where \(u\) is
the difference of the two inducing exponents. This is the sine-power
kernel of `RealSwapLandingRankOne`, with a complex exponent.

The proof uses the substitution \(y=\cot\theta\) from
`RealSwapLandingRankOne.integral_eq_integral_cotan`. On the substitution
interval, \(1+\cot^2\theta=\sin(\theta)^{-2}\) and
\(\sin(\theta)(\cot\theta\pm i)=\exp(\pm i\theta)\). Thus a mode of
degree \(m=|k|\), including the Jacobian, becomes the integral of
\((y\pm i)^m(1+y^2)^{-(u+m+1)/2}\) over the line.
`RealRankOneMoments.exists_differentiable_binomialChartIntegral` gives
integrability for \(\operatorname{Re}(u)>0\) and an entire continuation
after multiplication by \(1/(\Gamma(u/2)\Gamma((u+1)/2))\).

For a trigonometric polynomial, the proof applies finite Fourier inversion
and sums the regularized integrals with their Fourier coefficients.
