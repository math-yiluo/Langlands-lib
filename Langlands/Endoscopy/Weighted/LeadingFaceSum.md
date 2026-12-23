# Integrating the finite face expansion on the centralizer orbit

This is the passage from the double sum following (13) to the orbital integrals preceding (14) in Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*, §6.9, pp. 1807–1808. The face expansion itself is the conditional result of `LeadingFaceWeight`.

`LeadingFan.sumFaces` uses the common ambient faces and, inside each face, the Levi spaces of the centralizer arrangement on that face. Each summand carries the real descent coefficient, viewed in the complex numbers. The input family is only evaluated when this coefficient is nonzero. `integral_sumFaces` commutes the sum with integration and multiplication by a scalar for termwise integrable families.

For charts over one field, assume that the stabilizer in each indicated Levi lies in the base Levi and that each offset factor is left invariant under the corresponding parabolic. `Charts.faceSum_mul` evaluates the descended functions at a representative of the centralizer orbit. It distributes the inflated orbit test over the compact weight sum.

`Charts.positionValue_eq_sum` assumes the splitting identity at zero, invariance of height differences and absolute integrability on the product of the orbit with the compact. Fubini puts the compact integral inside the orbit integral. Translation of the vertices preserves the volume, so `Charts.integral_eq_faceSum` evaluates this inner weight integral. Each term is integrable by `LeadingFan.Pair.integrable_offset`. Moving the finite sum and its coefficients outside the integral gives the sum of `Inherited.Parabolic.orbitIntegral` values. Each uses the same centralizer discriminant and orbit measure. This calculation does not require a comparison between fields.
