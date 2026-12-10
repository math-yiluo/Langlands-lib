# The transform of a lifted family and the Gram identity on `[G]`

This module relates functions on `G(F) \ G(𝔸)` to functions on `[G] = A_G G(F) \ G(𝔸)`
through the ambient wave-packet profile. It also computes the transform of a family lifted
from the relative parameters `i(𝔞_M^G)^*` to `i𝔞_P^*` (Getz–Hahn 2024, §10.5; Arthur 2005,
§7, where `[G]` is the quotient by `A_G`).

## Quotient lifts by the profile

Let `b` be nonzero, smooth and compactly supported on the coordinates `eG` of `𝔞_G^*`, with
profile `B = ambientWavePacketProfile eG b`. Let `ambientProfileQuotientLift hG eG b f` be
the function `g ↦ B(g) f([g])` on `G(F) \ G(𝔸)`.

- `memLp_of_ambientProfileQuotientLift`: if a square-integrable function on `G(F) \ G(𝔸)` is
  the quotient lift of `f`, then `f` is square integrable on `[G]`.
- `inner_of_ambientProfileQuotientLift`: the inner product of two quotient lifts is
  `∫_{A_G} ‖B‖²` times the inner product on `[G]`.
- `gram_of_ambientProfileQuotientLift`: assume `IsSplitCentreChart hG eG κ`. If `F₁`, `F₂` are
  the quotient lifts of `κ⁻¹ f₁`, `κ⁻¹ f₂` and `⟪F₁, F₂⟫ = (∫ ‖b‖² d(κ⁻¹ λ)) w`, then `f₁` is
  square integrable and `∫_{[G]} conj f₁ · f₂ = w`. The factor `∫_{A_G} ‖B‖² = κ ∫ ‖b‖² dλ`
  is Plancherel's formula `integral_norm_sq_ambientWavePacketProfile` (module
  `AdelicRelativeSpectralTransformPlancherel`).
- `gram_of_ambientProfileQuotientLift_of_eq` is the same statement for any measure equal to the
  quotient Haar measure on `G(F) \ G(𝔸)`, such as the discrete quotient measure in Arthur's
  transform `spectralTransform`.

## The transform of a lifted family

- `integral_relativeChartInverse_coefficients`: in adapted charts (`IsRelativeParameterChart`),
  take the integral over `i𝔞_P^*` of `∑ j, c j(y) b(z) E_j(i e(x))`, where
  `x = e⁻¹(er y + p^*(eG z))`. It equals the ambient profile of `b` times the integral over
  `i(𝔞_M^G)^*` of `∑ j, c j(y) E_j(i er(y))`. The chart carries the product of the measures
  `spectralMeasure` to `spectralMeasure`
  (`measurePreserving_spectralMeasure_prod_of_linearEquiv`), so the integral is one over a
  product. A central shift of the parameter multiplies an Eisenstein continuation by a
  character: `E(i(er y + p^* eG z))(g) = g^{i eG z} E(i er y)(g)` (`parameterPower`; by
  `eisensteinContinuationAmbientShift_of_regularParameter` with `eisensteinRegularParameter`).
  So the integrand factors and `integral_prod_mul` applies.
- `sum_integral_relativeChartInverse_coefficients`: for `κ ≠ 0`, summing over `i` with weights `n_i⁻¹` gives
  the ambient profile of `b` times `κ⁻¹ θ(g)`, where
  `θ(g) = ∑ i, n_i⁻¹ ∫ ∑ j, c i j(y) E_{ij}(i er_i(y))(g) dλ` and
  `dλ = κ • spectralMeasure`.
- `relativeTransformSum_descent`: `θ` is invariant under `A_G G(F)`, so it agrees with its value
  at the chosen representative of the class of `g` in `[G]`. Each single-generator term
  descends by `relativeWavePacketDescent` (module `AdelicRelativeWavePacketDescentProof`).
