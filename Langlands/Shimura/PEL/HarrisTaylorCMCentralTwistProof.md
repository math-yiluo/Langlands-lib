# Module and unitarity properties of the Harris central twists

Let \((\pi_K,\pi)\) be a module for the norm-one Harris pair, \(m\) an
integer, and \(r(k)=\sqrt{|\nu(k)|}\) on the Harris stabilizer, where
\(\nu\) is the multiplier; for \(n>0\) the multiplier is positive there, so
\(r(k)^2=\nu(k)\). The compact
twist is \(r(k)^{-m}\pi_K(p_K k)\). For a Lie vector \(x=(c,X)\),
the Lie twist is \(\pi(p_L x)-mc/2\). These are the actions defined in
`HarrisTaylorCMCentralRestoration`.

`harrisCentralTwist_isGKModule` places the orbit span of each vector for
the twisted action inside its orbit span for \(\pi_K\). Continuity of
the multiplier root and of normalization gives continuity of the
twisted matrix coefficients. Along a stabilizer tangent curve, the
derivatives of the root and of the normalized curve are \(c/2\) and
\(p_L x\), respectively. The product rule for the coefficient of
\(r(k)^{-m}\pi_K(p_K k)\) gives precisely the coefficient of the
Lie twist. Adjoint covariance follows from covariance on the norm-one
pair, intertwining of the adjoint actions by \(p_L\), and invariance of
the multiplier coordinate \(c\). These are the module laws of
Knapp–Vogan, *Cohomological Induction and Unitary Representations*
(1995), (1.86), printed p. 75, in the Library's tangent formulation.

`harrisCentralTwist_isEssentiallyUnitarizable` uses the same positive
Hermitian form as the unitarizable norm-one module. For the compact
action the two scalar factors in the form multiply to
\(r(k)^{-2m}=|\nu(k)|^{-m}\). For real-form \(x=(c,X)\),
\(p_L x\) belongs to the norm-one real form and its two infinitesimal
terms sum to zero. The real scalar \(-mc/2\) contributes once in each
argument, giving \(-mc\) times the form. This proves the two identities
in `IsHarrisEssentiallyUnitarizable` with exponent \(-m\), starting
from the invariance and skew-Hermitian identities in Knapp–Vogan (0.5),
printed p. 6.
