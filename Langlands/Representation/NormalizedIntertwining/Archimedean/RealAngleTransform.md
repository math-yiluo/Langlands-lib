# Fourier coefficients of the real rank-one angle transform

`angleTransform` integrates a translated function against
`(sin θ)^(u−1)` on the open interval from zero to `π`.
For `Re u > 0`, a translated exponential mode factors into the product of
the mode in the integration variable and the mode in the translation
variable. Its integral is therefore the original mode scaled by
`modeIntegral`. Linearity extends the identity to trigonometric polynomials.

`angleTransform_trigPoly` proves integrability on the angle interval,
preservation of the degree bound, and the multiplier identity for every
coefficient. On the specified parity class, the multiplier is the
generic recurrence multiplier with the Gamma quotient of the lowest mode
and its phase. `eq_angleTransform_of_coeff_eq` recovers the transformed
function from those coefficients by finite Fourier inversion.

`angleTransform_rotation_eq_blockFrobMap` applies the comparison to
rotation orbits in the compact subgroup of a real standard module.
The Frobenius coefficient formula gives the required identity on the
source parity class. Coefficients outside that class vanish. Thus on
these orbits the Frobenius map with the generic multiplier agrees with
the angle transform after inserting the lowest-mode scalar.
