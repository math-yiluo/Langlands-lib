# Left-translated differential of the group exponential

For a linear real reductive group, `expLeftDerivative Z` is the differential
at `Z` of the exponential coordinates centered at `exp Z`. Left translation
by `(exp Z)⁻¹` identifies the tangent space at `exp Z` with the Lie algebra.
The derivative in the ambient algebra consequently multiplies
`expLeftDerivative Z Y` on the left by the image of `exp Z`.

The pairing identity `form_expLeftDerivative` follows from the one-parameter
subgroup law and the ambient product rule. Differentiating
`exp (2 • (Z + t • Y)) = exp (Z + t • Y) * exp (Z + t • Y)` gives the sum of
the left-translated velocity and its conjugate by `(exp Z)⁻¹`. This conjugation
fixes `Z`. For an adjoint-invariant bilinear form `F`, pairing with `Z` therefore
leaves the function `s ↦ F Z (expLeftDerivative (s • Z) Y)` invariant under
doubling `s`. Continuity at zero along `s = 2⁻ⁿ`, together with the identity
differential of exponential coordinates at zero, gives
`F Z (expLeftDerivative Z Y) = F Z Y`.
