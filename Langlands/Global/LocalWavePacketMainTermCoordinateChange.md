# The inner product `(·,·)_P` under a change of coordinates of `𝔞_P^*`

Module `Langlands.Global.LocalWavePacketMainTermCoordinateChange`, namespace
`Langlands.Global.InducedInnerProductCoordinates`.

Lapid defines the pairing \((\phi,\psi)_P\) on
\(A_M P(F) U(\mathbb A)\backslash G(\mathbb A)\) with Iwasawa-compatible Haar
measures (Lapid 2011, §2, p. 311). In Iwasawa coordinates,
`inducedInnerProduct K hKc p l μM e β φ ψ` integrates over \(K\) and
\(M(F)\backslash M(\mathbb A)\), where the split factor is still present.
It averages over that factor with the weight \(\beta(y(H_P(m)))\).
Here \(y\) is `parameterCoordinates F P e`, dual to the basis
`e : ℝⁿ ≃ₗ[ℝ] 𝔞_P^*`, and \(\int\beta(y)\,dy=1\). Split-component
equivariance makes the modulus-corrected product invariant under \(A_M\).
With compatible Haar measures and \(dy\) on \(\mathfrak a_P\), the
normalized average gives the pairing on Lapid's quotient. The module
proves that the Library's pairing scales by the inverse of the change in
the measure on \(\mathfrak a_P\).

## Results

- `parameterCoordinates_trans`: the coordinates dual to the basis `e ∘ A` are
  `Aᵀ` applied to the coordinates dual to `e` (written `Matrix.toLin' (Matrix.transpose
  (LinearMap.toMatrix' A))`). Proof: expand `A (Pi.single j 1)` in the standard basis and use
  the bilinearity of `realParameterPairing`.
- `det_transpose_toLin'`: this transpose map has determinant `det A`.
- `integral_addHaar_eq_of_integral_eq`: for an additive Haar measure `μ₀` on `ℝⁿ`, two functions
  with the same Lebesgue integral have the same `μ₀`-integral (`μ₀` is a multiple of Lebesgue
  measure, `Measure.isAddLeftInvariant_eq_smul`).
- `integral_comp_linearMap_addHaar`: `∫ β(L y) dμ₀ = |det L|⁻¹ ∫ β dμ₀` for an invertible linear
  map `L` and continuous `β` (`Measure.map_linearMap_addHaar_eq_smul_addHaar`).
- `kernel_splitComponent_mul`: for `φ, ψ` equivariant under the canonical split component, `a`
  in that component and `x` of norm one, the integrand
  `β(y(m)) δ_P(m)⁻¹ φ(m g) conj ψ(m g)` of `(φ, ψ)_P` (`InducedInnerProductSesquilinear.kernel`)
  at `m = a x` equals `β(y(a))` times `δ_P(x)⁻¹ φ(x g) conj ψ(x g)`. The factor of `a` from
  `φ(a x g) conj ψ(a x g)` is `|δ_P(a)^{1/2}|² = δ_P(a)`, which cancels `δ_P(a)⁻¹`
  (`norm_modulus_mul_sq`), and `y(a x) = y(a)` (`characterLog_map_mul_normOne`).
- `inducedInnerProduct_trans`: for a rational Levi subgroup `l`, a Haar measure `μM` on `M(𝔸)`,
  continuous weights `β, β'` with `∫ β = ∫ β' = 1`, and continuous `φ, ψ` that are left invariant
  under the image of `M(F)` and equivariant under the canonical split component,
  `inducedInnerProduct … (A.trans e) β' φ ψ = |det A|⁻¹ * inducedInnerProduct … e β φ ψ`.
- `inducedInnerProduct_trans_of_squareIntegrable`: the same for `φ, ψ` in `A^2_P`
  (`IsSquareIntegrableInducedForm`), whose continuity, invariance and equivariance are fields of
  that predicate.

## Proof of `inducedInnerProduct_trans`

The proof follows the diagonal computation `InducedInnerProductGram.kernel_self_data` (module
`Langlands.Global.AdelicInducedInnerProductGramCoordinateProof`). The quotient measure of `μM`
on `M(F)\M(𝔸)` is `c` times that of the chosen Haar measure. By
`InducedInnerProductGram.integral_rationalQuotient_haar`, which writes `M(𝔸)` as the product of
the positive split component `A` and the norm-one subgroup and integrates over the fundamental
domain `A × D¹`, the inner integral of `(φ, ψ)_P` for coordinates `e₁` and weight `β₁` at `g` is
`c · (∫_A β₁(y_{e₁}(a)) da) · (∫_{D¹} δ_P(x)⁻¹ φ(x g) conj ψ(x g) dx)`
(`kernel_splitComponent_mul`, `kernel_rational_mul`, `continuous_kernel`). Only the factor
`∫_A β₁(y_{e₁}(a)) da` depends on `e₁` and `β₁`. The coordinates `y_e` are a homeomorphism
`torusCoordinateHomeomorph` of `A` onto `ℝⁿ` that turns multiplication into addition, so the
image `μ₀` of the Haar measure of `A` is an additive Haar measure
(`isAddHaarMeasure_map_of_map_mul`). With `y_{e∘A} = Aᵀ y_e`,
`∫_A β'(Aᵀ y_e(a)) da = |det A|⁻¹ ∫ β' dμ₀ = |det A|⁻¹ ∫ β dμ₀ = |det A|⁻¹ ∫_A β(y_e(a)) da`,
and the outer integral over `K` is linear in the constant factor.
