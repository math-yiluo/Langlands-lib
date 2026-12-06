# Polar integration on the Harris unitary group

`exists_harrisBallBoost_lintegral` integrates a measurable nonnegative compact
bi-invariant function along the boosts \(a_t\) for \(t>0\). For the distinguished
signature \((m,1)\) with \(m=r+1\), the radial density is
\(\sinh(t)^{2m-1}\cosh(t)\). The Haar normalization contributes a finite
positive constant independent of the function.
`harrisBallRadialMeasure m` is the measure on the real line with this density
against Lebesgue measure restricted to \(t>0\). The theorem
`exists_harrisBallBoost_lintegral_radialMeasure` uses this measure directly.

The proof uses the ball and compact coordinates of `HarrisBallHaar`. The section
at a point of radius \(t\) belongs to the compact double coset of \(a_t\), by
`HarrisBallCartan`. Compact bi-invariance therefore makes the integrand in the
compact variable constant. The remaining ball integral is the radial
pushforward in `HarrisBallRadialMeasure`. The constant is the product of the
Haar comparison scalar, the compact group's Haar mass and the constant from the
ball's radial pushforward.
