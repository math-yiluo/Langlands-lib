# The weak intertwining integral in inversion coordinates

`inversionCoordinateIntegrand` evaluates the source section \(f\) at \(w^{-1}n(x)wg\), where \(x\) lists the scalar inversion coordinates and \(n(x)\) belongs to the permuted parabolic's unipotent radical.

The measure in `IsIntertwiningIntegral` is the pushforward of the product measure on scalar inversion coordinates. The map to the quotient lifts the measurable forward radical point to the target radical, then takes its left coset by the continuous quotient map. `measurable_inversionQuotientPoint` uses the Borel structures on the field and the quotient.

`hasIntegral_inversionCoordinates` derives the scalar convergence and evaluation formulas for the product measure. For each smooth functional on the embedded inducing representation, `IsIntertwiningIntegral` supplies an integrable scalar function on the quotient and its integral. The composite with `inversionQuotientPoint` is the functional applied to `inversionCoordinateIntegrand`. The underlying functions in the two induction models agree by the identity on the coefficient space used by `toLeviTwisted`. Change of variables for the pushforward transfers integrability and the value of the scalar integral to the product measure.
