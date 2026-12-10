# Plancherel's formula for the ambient wave-packet profile

Let `eG` be coordinates of `𝔞_G^* = X^*(G) ⊗ ℝ` in which the Haar measure of `A_G` is `κ` times
Lebesgue measure (`IsSplitCentreChart hG eG κ`), and let `b` be a smooth compactly supported
function on these coordinates. The profile is
`B(a) = ∫ b(z) a^{i eG(z)} dz` (`ambientWavePacketProfile eG b`), where `dz` is the profile's
coordinate measure `spectralMeasure m = (2π)^{-m} Lebesgue` on the coordinates `z` of `i𝔞_G^*`.
`integral_norm_sq_ambientWavePacketProfile` proves

`∫_{A_G} |B(a)|² da = κ ∫ |b(z)|² dz`

for the Haar measure `positiveCentreHaarMeasure F G hG` of `A_G`. This is the classical
Plancherel theorem on `ℝ^m`, transported to `A_G` by the logarithm `H_G`. Under the duality
convention of Arthur 2005, §7, p. 32 (the measure on `i𝔞_G^*` dual to a Haar measure on `𝔞_G`),
the measure on `i𝔞_G^*` dual to the Haar measure of `A_G` is `ν = κ⁻¹ dz` in these
coordinates; it coincides with `dz` exactly when `κ = 1`. Writing
`B(a) = ∫ (κ b)(z) a^{i eG(z)} dν(z)`, the formula is Plancherel's identity
`∫_{A_G} |B|² da = ∫ |κ b|² dν` for these dual measures. In the Library it is used to pass from Gram identities
on `G(F) \ G(𝔸)` to Gram identities on `[G] = A_G G(F) \ G(𝔸)`, where the relative transform
of Getz–Hahn 2024, §10.5, (10.22)–(10.24), integrates over the relative parameters
`i(𝔞_M^G)^*` only.

## Proof

- `realParameterPairing_eq_inner_parameterCoordinates`: the pairing of `e z` with `H ∈ 𝔞_G` is
  the Euclidean inner product of `z` with the coordinates of `H` dual to `e`.
  `complexParameterPairing_imaginaryParameter_eq_mul_I`: the complex pairing of `i ν` is `i`
  times the real pairing of `ν`.
- `profileCoefficientSchwartz` reads `b` as a Schwartz function on Euclidean space.
  `profileInCoordinates` is `t ↦ (2π)^{-m} 𝓕⁻ b ((2π)⁻¹ t)`. Then
  `ambientWavePacketProfile_eq_profileInCoordinates` shows `B(a)` is `profileInCoordinates` at
  the coordinates of `H_G(a)`, by unfolding `spectralMeasure` and the inverse Fourier transform.
- The main theorem pushes the Haar measure of `A_G` forward to `κ • volume`
  (`IsSplitCentreChart`, `map_eq`). It then rescales by `2π`
  (`Measure.integral_comp_inv_smul_of_nonneg`) and applies Plancherel for Schwartz functions
  (`SchwartzMap.integral_norm_sq_fourier` with `fourier_fourierInv_eq`). The constants
  `(2π)^{-m}` cancel against the density of `spectralMeasure`.
