# Minimal Cartan support for singular exponential numerators

`VanishesOnRegularCartan` means that the function vanishes at every regular group element whose adjoint action fixes the Cartan subalgebra pointwise. This is the vanishing condition needed on the more compact side of a real-root wall.

`exists_zero_rate_of_ne_zero` applies to a function with a polynomial Weyl bound, a regular Casimir representative and local Cartan numerators given by simple exponential sums over a Weyl orbit. The orbit may have repetitions. All the exponents are assumed real on the coroots of real root triples. If the function vanishes on every inverse Cayley neighbor but is nonzero at a regular product of a compact Cartan element and a split exponential, some orbit exponent has zero real part on the split space.

This is a singular variant of the chamber argument in `SignedCartanNumerator`. Start with the expansion at the given element and translate the coefficients to a common origin. A generic shift reaches an open facet of each wall without introducing extra roots. In `derivative_zero_of_inverseCayley`, reality of the coroot values rewrites the split expansion in wall coordinates. On the inverse Cayley side regularity off the wall gives the zero expansion. Casimir matching (`sliceWallDerivative_matching`) then gives zero normal derivative, and removing the shift preserves vanishing on an open set of the wall.

Apply `IsRealWallChamber.zero_rate` using these derivatives and the ray growth bound. If every exponent had nonzero rate, every grouped coefficient would vanish. The expansion at the starting point would then vanish by `sum_cartanOrbitCoefficient`. The square formula `cartanSliceDenominator_sq` and regularity ensure that the denominator there is nonzero, giving a contradiction.
