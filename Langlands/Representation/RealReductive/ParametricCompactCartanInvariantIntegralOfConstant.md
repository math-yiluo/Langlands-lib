# Parametric compact Cartan regularity from constant regularity

`parametricCompactCartanInvariantIntegralOfConstant` proves
`ParametricCompactCartanInvariantIntegralOfConstantStatement`. Its
premise is `CompactCartanInvariantIntegralStatement`, with the same two
independent universe parameters as the parametric conclusion.

The order-zero estimate in the constant theorem yields absolute
convergence on the regular compact Cartan via
`CompactCartanOrbitalConvergence`. This gives linearity of the invariant
integral there by Bochner integration. Clause (iii) of the constant
theorem supplies a smooth extension across the compact-root walls for
each Schwartz function. In exponential coordinates, density of the
regular set gives uniqueness on the extension domain. Uniqueness and
linearity on regular points make the extension linear.

At any finite derivative order, the constant seminorm estimate applies
to finitely many Cartan basis words. The correspondence between
invariant words and exponential-coordinate derivatives bounds the
operator norms of those derivatives on regular points by a finite sum
of source seminorms. Continuity of the derivatives and regular density
give the same bounds throughout the extension domain.

`SchwartzFamilyFiniteNorm` makes the test-function slices smooth in this
finite-sum norm and identifies their parameter derivatives. Applying
`boundedLinearImageSmoothFamily` in the \(\rho\)-cover exponential
coordinates gives joint regularity at the chosen order and identifies a
parameter derivative with the extension of the corresponding slice.
The linear extension is the same at every order, so joint smoothness
holds across the compact-root walls and restricts to joint smoothness
on regular points. The constant seminorm estimate applied to each
parameter derivative slice gives clause (ii), since the seminorm
depends only on values on the open regular locus.

This is the smooth-family step in Wallach, *Real Reductive Groups I*
(1988), Theorem 7.4.10, printed pp. 249–250, using the constant
regularity theorem in Theorem 7.4.6, printed p. 247. The seminorm bounds
for parameter derivatives correspond to I2 in Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), §3.2, printed
pp. 579–580.
