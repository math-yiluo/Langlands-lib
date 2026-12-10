# The relative transform: Arthur's formula, closedness and the Gram identity

This module defines the transform of a smooth compactly supported family on the relative
parameters `i(𝔞_{M i}^G)^*` and proves the Gram identity it satisfies on `[G] = A_G G(F) \ G(𝔸)`
(Getz–Hahn 2024, (10.22)–(10.24); Arthur 2005, §7). It also shows that the Weyl-compatible
families on the relative parameters form a complete space.

## Definition

`relativeTransformSum er nP κ c E` is the function on `G(𝔸)`
`g ↦ ∑ i, n_i⁻¹ ∫ ∑ j, c i j(λ) E_{ij}(i er_i(λ))(g) dλ`, with `dλ = κ • spectralMeasure (m i)`
on the coordinates `er i` of `(𝔞_{M i}^G)^*`. This is the integral in clause 2 of
`RelativeSpectralTransformStatement`.

## Results

- `relativeArthurFormula_eq`, Arthur's formula for a lifted family. Assume adapted charts
  (`IsRelativeParameterChart`), `κ ≠ 0`, and a nonzero smooth compactly supported `b` on the
  coordinates of `𝔞_G^*`. Take Arthur's transform on `G(F) \ G(𝔸)` of the coefficients
  `c i j(y) b(z)`, where `(y, z)` are the coordinates of `x ∈ 𝔞_{P i}^*` given by
  `relativeChartInverse`. It equals `ambientProfileQuotientLift hG eG b` of
  `y ↦ κ⁻¹ θ(y.out)`, `θ = relativeTransformSum`. The proof uses the descent of `θ` to `[G]`
  (`relativeTransformSum_descent`), the description of the quotient lift by the profile
  (`wavePacketProductPairing`, module `AdelicWavePacketProductPairing`, and
  `ambientProfileQuotientLift_eq_of_descent`, module
  `AdelicRelativeWavePacketOrthogonalityReduction`) and the change of variables
  `sum_integral_relativeChartInverse_coefficients`. `relativeTransformSum_descent` and
  `sum_integral_relativeChartInverse_coefficients` are in the module
  `AdelicRelativeSpectralTransformGram`.
- `isClosed_relativeSymmetricFamilySpace`: the Weyl-compatible families form a closed subspace
  of `relativeSpectralFamilySpace`. It is the set of families satisfying almost-everywhere
  intertwining relations `Φ_{i'} ∘ τ = M Φ_i`, which is closed by
  `isClosed_setOf_forall_ae_intertwined` because the `τ i i' t` preserve Lebesgue measure. Hence
  `completeSpace_relativeSymmetricFamilySpace`.
- `memLp_smul_spectralMeasure`: continuous compactly supported functions are square integrable
  for every finite multiple of `spectralMeasure`.
- `relativeTransformSum_gram`, the Gram identity. For smooth compactly supported Weyl-compatible
  families `Φ₁`, `Φ₂` with coefficients `c_k` and Eisenstein continuations `E_k`, the
  transforms `θ_k = relativeTransformSum er nP κ c_k E_k` are square integrable on `[G]`, and
  `∫_{[G]} conj θ₁ · θ₂ = ⟪Φ₁, Φ₂⟫`.

## Proof of the Gram identity

Fix the bump `b = spectralBump nG` on the coordinates of `𝔞_G^*` and lift each `Φ_k` to
Arthur's family `L_b Φ_k`, `(L_b Φ)_i(x) = b(z) • Φ_i(y)` (`relativeFamilyLift`). The lift is
Weyl compatible in Arthur's sense (`relativeFamilyLift_mem_symmetricFamilySpace`), smooth and
compactly supported (`relativeFamilyLift_isSmoothCompactFamily`), and multiplies inner products
by `∫ ‖b‖² d(κ⁻¹ • spectralMeasure nG)` (`inner_relativeFamilyLift`); these results are in the
module `AdelicRelativeSpectralTransformLift`.

Arthur's spectral transform `spectralTransform` is a linear isometry. Its value at `L_b Φ_k` is
given by Arthur's formula. By `relativeArthurFormula_eq` that value is the quotient lift by the
profile of `b` of `κ⁻¹ θ_k`. So the inner product of the two values is `⟪Φ₁, Φ₂⟫` times
`∫ ‖b‖²`. `gram_of_ambientProfileQuotientLift_of_eq` (module
`AdelicRelativeSpectralTransformGram`) divides out the profile, using Plancherel's formula
`∫_{A_G} |B|² = κ ∫ |b|²`, and gives the Gram identity on `[G]`.
