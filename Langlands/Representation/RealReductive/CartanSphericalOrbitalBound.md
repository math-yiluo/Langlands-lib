# Uniform spherical orbital bounds from invariant integral regularity

`HasUniformSphericalOrbitalBound` means that one exponent \(r\geq 0\) gives
absolute convergence of the orbital integrals of \(\Xi(1+\sigma)^{-r}\)
at every regular point of a Cartan. Their products with the square root
of the absolute Weyl discriminant have a common bound.

`hasUniformSphericalOrbitalBound_of_invariantIntegralRegularity` uses the
order-zero, unweighted seminorm clause of
`InvariantIntegralRegularityStatement`. The clause supplies a finite
list of seminorms on the group. The positive Schwartz majorants from
`SphericalXiWeightMajorants` supply a single exponent and an increasing
sequence with simultaneous bounds in those seminorms. At a regular
point, the real-root sign has absolute value one, and the magnitude of
the Weyl denominator equals the square root of the absolute discriminant.
The supremum of the majorants dominates the spherical weight on the
Cartan quotient. Monotone convergence gives the same bound on the
normalized absolute integral of the weight. The denominator is positive
in absolute value there, so the bound also gives integrability.

`exists_integrable_mul_sphericalXiWeight_of_invariantIntegralRegularity`
chooses compatible measures on each Cartan quotient and uses the
Cartan-length comparison under conjugation. It applies the finite
Cartan cover argument of `CartanCharacterWeightFiniteCover` with the
resulting orbital estimates and a polynomial bound on the normalized
regular character. Both results apply in arbitrary split rank under
the stated hypotheses.

The uniform orbital estimate is the form of Harish-Chandra's
*Discrete series for semisimple Lie groups II* (1966), Theorem 5,
printed p. 32. The proof here uses the order-zero part of the invariant
integral seminorm estimate in Wallach, *Real Reductive Groups I* (1988),
§7.4.6 and §§7.4.8–7.4.10, printed pp. 247–250. Harish-Chandra's
Theorem 7 and its corollary, printed pp. 38–39, and Wallach's
Corollary 8.6.3, printed p. 322, give the character-weight argument.
