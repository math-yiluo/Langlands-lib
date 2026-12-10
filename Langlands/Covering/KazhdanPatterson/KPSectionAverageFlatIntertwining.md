# Flat deformation of the section average

Kazhdan and Patterson pass from `𝓕₀(ω)` to the realization induced from
the star subgroup by a torus average in *Metaplectic forms* (1984),
§II.1, pp. 108–110. The factored integrals in that realization use the
same unramified deformation of the inducing data as the original flat
sections.

`kpSectionAverage_flatBorelFamily` expresses this compatibility. The
height at a left translate by a torus element is the height at the
original argument times the value of the torus twist. The inverse
character in the average cancels that value at every representative.
The twist of a star character still restricts to the twist of the
power-center character and stays trivial on rational torus elements by
the product formula.

`KPSectionAverageFlatIntertwiningStatement` gives absolute integrability
of the standard intertwining integrand of the flat averaged section
when the twisted exponent is dominant. It assumes a compact averaging
quotient with a finite measure and an additive adelic Haar measure of
covolume one. The proof shifts the spherical bound of the original
section by the real parts of the flat parameters and applies
`integrable_kpSectionIntertwiningIntegrand` on the product of the
torus quotient and the Weyl inversion coordinates. Integrating out
the torus quotient gives the claimed integrability by the flat
averaging identity.
