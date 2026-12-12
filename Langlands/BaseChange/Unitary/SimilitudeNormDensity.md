# Elementary trace densities and the torus norm

This is a normalization calculation for the twisted elementary trace formula of Labesse (1990, Proposition 7′). For an unramified similitude datum of positive matrix size, `elementaryTraceDensity_mul_halfModulus_norm` identifies the product of the upper elementary density and upper half-modulus at $t$ with the base elementary factor at the torus norm of $t$. The base root data must satisfy `HasMatrixRootData`. The theorem `standardLevi_elementaryTraceDensity_mul_halfModulus_norm` gives the same formula on each extended standard Levi with the corresponding base Levi root data.

## Scaling of the coefficient algebra

The character `SimilitudeModel.coefficientAbs` of the coefficient units is the product of the normalized absolute values in the field factors. It equals the additive Haar modulus of multiplication by the unit, by `addEquivAddHaarChar_unitMulLeft` and the product formula for additive Haar scaling in `GradedTriangularModulus`.

Let $d$ be the cyclic degree. The character is invariant under the coefficient action because the action transports multiplication to multiplication by the transformed unit. Scalar extension raises the character to the $d$th power. Indeed, a basis of the cyclic algebra and the tensor coordinates identify the extended coefficient algebra additively with $d$ copies of the base coefficient algebra. The coordinate map is continuous by its finite sum expression, and open by the open mapping theorem for sigma-compact groups. Multiplication by an extended unit acts by multiplication by the original unit in each copy.

## Ratios of diagonal entries

For each pair of indices $i,j$, `radicalRatio` takes the ratio of the two diagonal entries in those factors where the block of $i$ precedes that of $j$, and one elsewhere. The idempotent `radicalIndicator` of the selected factors extends from the base, so the ratio commutes with both extension and the generator. Applying the invariant character to the ordered norm gives its $d$th power. This ordered norm equals the extension of the descended torus norm. Cancelling the positive exponent $d$ on nonnegative reals proves `coefficientAbs_radicalRatio_norm`.

## From the radical to the Levi

Reordering the product in `SimilitudeModel.closedRestrictCharacter_sq` expresses the square of the radical modulus as the product of these absolute values over all pairs. Taking the positive roots proves `radicalHalfModulus_norm`. Singleton blocks give the full Borel case. For a standard Levi, `standardLevi_sqrt_closedRestrictCharacter` factors the full half-modulus as the Levi half-modulus times the standard radical half-modulus. Cancelling the common radical factor proves `standardLevi_halfModulus_norm`. Finally `ClosedSemidirect.Triple.elementaryTraceDensity_mul_halfModulus` expresses the density times the half-modulus as the inverse half-modulus, so the base formulas from `SimilitudeElementaryDensity` supply the asserted elementary factors.
