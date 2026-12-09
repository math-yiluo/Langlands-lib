# Absolute convergence and parameter holomorphy for star intertwining integrals

Kazhdan and Patterson use the second realization of the long intertwining integral in
*Metaplectic forms*, Proposition II.1.2, p. 110. This module gives the bounds and parameter
holomorphy used for the adelic integral in the chamber where the consecutive real exponents
differ by more than one.

`kpFlatIntertwiningAbsoluteConvergenceSet` consists of the parameters for which the flat
intertwining integrand for a given section, Weyl element and evaluation point is
absolutely integrable for the product of the given additive measure on its inversion
coordinates.

For a continuous function bounded by a constant times the spherical weight of exponent
\(l+\rho\), `integrable_borelIntertwiningIntegrand_of_sphericalBound` proves absolute
integrability at every evaluation point and for every Weyl element when \(l\) is dominant.
The lift of the unipotent group is compatible with the block lifts because the projection
is surjective and its kernel is central and killed by \(n\). The spherical majorant is
therefore the pullback of the integrable linear-group weight of
`KPSectionIntertwiningMajorant`. Continuity gives measurability of the integrand.
For a flat family, the spherical bound for the original function passes to each
deformation with \(l\) replaced by \(l+\operatorname{Re}\nu\). For additive Haar
measure of covolume one this gives absolute convergence throughout the dominant
chamber.

`differentiableOn_kpNormalizedIntertwining_flatBorelFamily_of_integrable` assumes absolute
integrability of the flat family throughout the chamber at the chosen evaluation point.
It bounds the integrand near each parameter by the sum of its absolute values at the
vertices of a real parameter box contained in the chamber. Holomorphy follows by
dominated integration of the pointwise entire family. The inverse target height is
entire in the parameter and preserves holomorphy.

`WeilHilbertSymbol.hasKPEisensteinSphericalBound_of_star_pureTensor` provides the
spherical bound for a star-induced section with the hypotheses of `KPStarSectionDomination`.
It also uses the triviality of the star character on the lifted rational diagonal
elements. The representative of the identity class in the rational torus modulo the
rational power-center torus has trivial character and half-modulus, the latter by
the product formula. The corresponding term of the norm sum is therefore the norm
of the section itself. The sum bounds it by a constant times the weight of exponent
\(l+\rho\).
