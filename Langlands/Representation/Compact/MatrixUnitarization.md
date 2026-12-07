# Unitarization of continuous matrix representations of compact groups

The module `Langlands.Representation.Compact.MatrixUnitarization` proves that a continuous
homomorphism `τ : K →* Matrix m m ℂ` from a compact topological group `K` (with `m` a finite
type) is conjugate to a homomorphism with unitary values: there is an invertible matrix `B` with
`B * τ k * B⁻¹ ∈ Matrix.unitaryGroup m ℂ` for every `k : K`.

This is the averaging argument recorded by Folland, *A Course in Abstract Harmonic Analysis*,
second edition (2015), Section 5.1, printed p. 138 (PDF p. 151), in the remark after
Proposition 5.4: averaging an inner product over the group gives an invariant inner product.

## Declarations

- `matrixIntegral μ F`: the entrywise Bochner integral `Matrix.of fun a b => ∫ g, F g a b ∂μ` of a
  matrix-valued function `F : K → Matrix m m ℂ`.
- `mul_matrixIntegral_mul`: for entrywise integrable `F` and constant matrices `A`, `C`,
  `A * matrixIntegral μ F * C = matrixIntegral μ (fun g => A * F g * C)`.
- `dotProduct_matrixIntegral_mulVec`: for entrywise integrable `F`,
  `x ⬝ᵥ (matrixIntegral μ F *ᵥ y) = ∫ g, x ⬝ᵥ (F g *ᵥ y) ∂μ`.
- `isHermitian_matrixIntegral`: the entrywise integral of Hermitian matrices is Hermitian.
- `CompactMatrixUnitarizationStatement K m`: the proposition that every continuous
  `τ : K →* Matrix m m ℂ` admits such a `B`; its arguments carry all hypotheses on `K` and `m`
  (group, topology, topological group, compactness; `m` finite with decidable equality).
- `exists_isUnit_conj_mem_unitaryGroup`: the theorem for a given continuous `τ`.
- `compactMatrixUnitarization : CompactMatrixUnitarizationStatement K m`.

## Proof

Give `K` its Borel σ-algebra and let `μ` be the Haar measure `Measure.haarMeasure ⊤`. Put
`F g = (τ g⁻¹)ᴴ * τ g⁻¹` and `H = matrixIntegral μ F`. The entries of `F` are continuous, hence
integrable on the compact group.

- **Invariance.** `F (k⁻¹ * g) = (τ k)ᴴ * F g * τ k`, so by `mul_matrixIntegral_mul` and the left
  invariance of `μ` (`MeasureTheory.integral_mul_left_eq_self`), `(τ k)ᴴ * H * τ k = H`.
- **Positivity.** `H` is Hermitian because each `F g` is (`isHermitian_matrixIntegral`). For
  `x ≠ 0`, `star x ⬝ᵥ (H *ᵥ x)` is the integral of the real continuous function
  `g ↦ ∑ i, ‖(τ g⁻¹ *ᵥ x) i‖ ^ 2`, which is nonnegative and equals `∑ i, ‖x i‖ ^ 2 > 0` at `g = 1`;
  the Haar measure charges open sets, so the integral is positive
  (`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`). Hence `H` is positive definite
  (`Matrix.PosDef.of_dotProduct_mulVec_pos`).
- **Square root.** A positive definite matrix is strictly positive in the matrix order, so
  `CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self` gives an invertible `B` with
  `H = star B * B`.
- **Unitarity.** `(B τ B⁻¹)ᴴ (B τ B⁻¹) = (B⁻¹)ᴴ ((τ k)ᴴ H τ k) B⁻¹ = (B⁻¹)ᴴ H B⁻¹ =
  (B B⁻¹)ᴴ (B B⁻¹) = 1`, which is `Matrix.mem_unitaryGroup_iff'`.
