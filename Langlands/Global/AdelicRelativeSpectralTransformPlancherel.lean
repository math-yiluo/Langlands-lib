import Langlands.Global.AdelicRelativeSpectralTransformSpaces
import Langlands.Global.AdelicAmbientWavePacketProfileFourier

/-! # Plancherel's formula for the ambient wave-packet profile

For coordinates `eG` of `𝔞_G^* = X^*(G) ⊗ ℝ` in which the Haar measure of `A_G` is `κ` times
Lebesgue measure (`IsSplitCentreChart hG eG κ`) and a smooth compactly supported coefficient
`b`, the profile `B(a) = ∫ b(z) a^{i eG(z)} dz` (`ambientWavePacketProfile`, with
`dz = spectralMeasure`) satisfies `∫_{A_G} |B(a)|² da = κ ∫ |b(z)|² dz`
(`integral_norm_sq_ambientWavePacketProfile`). -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct FourierTransform NNReal ENNReal InnerProductSpace

namespace Langlands.Global

open GroupScheme AdelicGroupPoints RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {m : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "τ" => (2 * Real.pi)

private theorem twoPi_pos' : 0 < τ := mul_pos (by norm_num) Real.pi_pos

omit [NumberField F] in
/-- The pairing of `e z` with `H` is the Euclidean inner product of `z` with the coordinates of
`H` dual to `e`. -/
theorem realParameterPairing_eq_inner_parameterCoordinates
    (e : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) (z : Fin m → ℝ)
    (H : RealCharacterDual F G) :
    realParameterPairing F G (e z) H =
      ⟪WithLp.toLp 2 z, WithLp.toLp 2 (parameterCoordinates F G e H)⟫_ℝ := by
  have h : (realParameterPairing F G).flip H ∘ₗ e.toLinearMap =
      Fintype.linearCombination ℝ (parameterCoordinates F G e H) := by
    apply (Pi.basisFun ℝ (Fin m)).ext
    intro j
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.flip_apply, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have hz := LinearMap.congr_fun h z
  rw [Fintype.linearCombination_apply] at hz
  change realParameterPairing F G (e z) H = _ at hz
  rw [hz, PiLp.inner_apply]
  simp [smul_eq_mul, mul_comm]

omit [NumberField F] in
/-- The complex pairing of an imaginary parameter `i ν` is `i` times the real pairing of `ν`. -/
theorem complexParameterPairing_imaginaryParameter_eq_mul_I (ν : RealCharacterParameter F G)
    (H : RealCharacterDual F G) :
    complexParameterPairing F G (imaginaryParameter F G ν) H =
      (realParameterPairing F G ν H : ℂ) * Complex.I := by
  induction ν using TensorProduct.inductionOn with
  | tmul t χ =>
    rw [imaginaryParameter, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
      complexParameterPairing_tmul, realParameterPairing_tmul, Complex.ofReal_mul]
    change ((t : ℂ) * Complex.I) * (H χ : ℂ) = (t : ℂ) * (H χ : ℂ) * Complex.I
    ring
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, Complex.ofReal_add, add_mul]

section Centre

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The coefficient `b`, read on Euclidean space, as a Schwartz function. -/
def profileCoefficientSchwartz (b : (Fin m → ℝ) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbc : HasCompactSupport b) : SchwartzMap V ℂ := by
  let q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  exact (hbc.comp_homeomorph q.toHomeomorph).toSchwartzMap (hb.comp q.contDiff)

theorem profileCoefficientSchwartz_apply (b : (Fin m → ℝ) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbc : HasCompactSupport b) (s : V) :
    profileCoefficientSchwartz b hb hbc s = b s.ofLp := rfl

/-- The profile as a function of the coordinates `t` of `H_G(a)` dual to `e`:
`(2π)^{-m} 𝓕⁻ b ((2π)⁻¹ t)`. -/
def profileInCoordinates (b : (Fin m → ℝ) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbc : HasCompactSupport b) (t : Fin m → ℝ) : ℂ :=
  (τ⁻¹ ^ m : ℝ) • (𝓕⁻ (profileCoefficientSchwartz b hb hbc)) (τ⁻¹ • WithLp.toLp 2 t)

theorem continuous_profileInCoordinates (b : (Fin m → ℝ) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbc : HasCompactSupport b) : Continuous (profileInCoordinates b hb hbc) := by
  unfold profileInCoordinates
  exact (continuous_const (y := (τ⁻¹ ^ m : ℝ))).smul
    ((𝓕⁻ (profileCoefficientSchwartz b hb hbc)).continuous.comp
    ((continuous_const (y := (τ⁻¹ : ℝ))).smul (PiLp.continuous_toLp 2 _)))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem ambientWavePacketProfile_eq_profileInCoordinates
    (e : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (b : (Fin m → ℝ) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (g : AdelicGroupPoints F G) :
    ambientWavePacketProfile e b g =
      profileInCoordinates b hb hbc (parameterCoordinates F G e (characterLog F G g)) := by
  rw [ambientWavePacketProfile, spectralMeasure, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal twoPi_pos'.le, profileInCoordinates,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  rw [← (PiLp.volume_preserving_ofLp (Fin m)).integral_comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  rw [parameterPower, complexParameterPairing_imaginaryParameter_eq_mul_I,
    realParameterPairing_eq_inner_parameterCoordinates, profileCoefficientSchwartz_apply,
    real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ twoPi_pos'.ne', one_mul]
  change b z.ofLp * Complex.exp ((⟪z, _⟫_ℝ : ℝ) * Complex.I) = _
  exact mul_comm _ _

/-- **Plancherel for the ambient profile.** In coordinates `eG` with
`IsSplitCentreChart hG eG κ`, `∫_{A_G} |B(a)|² da = κ ∫ |b(z)|² dz` for
`B = ambientWavePacketProfile eG b` and `dz = spectralMeasure m`. -/
theorem integral_norm_sq_ambientWavePacketProfile (hG : IsConnectedReductive G)
    (eG : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) (κ : ℝ≥0)
    (hchart : IsSplitCentreChart hG eG κ)
    (b : (Fin m → ℝ) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∫ a : canonicalSubgroup F G, ‖ambientWavePacketProfile eG b a.val‖ ^ 2
        ∂(positiveCentreHaarMeasure F G hG) =
      (κ : ℝ) * ∫ z, ‖b z‖ ^ 2 ∂(spectralMeasure m) := by
  set Φ := profileInCoordinates b hb hbc with hΦ
  set Bs := profileCoefficientSchwartz b hb hbc with hBs
  have hcont : Continuous fun t => ‖Φ t‖ ^ 2 :=
    ((continuous_profileInCoordinates b hb hbc).norm).pow 2
  have h1 : ∫ a : canonicalSubgroup F G, ‖ambientWavePacketProfile eG b a.val‖ ^ 2
      ∂(positiveCentreHaarMeasure F G hG) =
      ∫ t, ‖Φ t‖ ^ 2 ∂((κ : ℝ≥0∞) • volume) := by
    rw [← hchart.map_eq, integral_map hchart.measurable.aemeasurable
      hcont.aestronglyMeasurable]
    simp only [ambientWavePacketProfile_eq_profileInCoordinates eG b hb hbc, hΦ]
  have h2 : ∫ t, ‖Φ t‖ ^ 2 = ∫ s : V, ‖Φ s.ofLp‖ ^ 2 :=
    ((PiLp.volume_preserving_ofLp (Fin m)).integral_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toHomeomorph.measurableEmbedding
      (fun t => ‖Φ t‖ ^ 2)).symm
  have h3 : ∫ s : V, ‖Φ s.ofLp‖ ^ 2 =
      (τ⁻¹ ^ m) ^ 2 * ∫ s : V, ‖(𝓕⁻ Bs) (τ⁻¹ • s)‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    funext s
    rw [hΦ, profileInCoordinates, norm_smul, mul_pow, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have h4 : ∫ s : V, ‖(𝓕⁻ Bs) (τ⁻¹ • s)‖ ^ 2 = τ ^ m * ∫ s : V, ‖(𝓕⁻ Bs) s‖ ^ 2 := by
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
      (fun s => ‖(𝓕⁻ Bs) s‖ ^ 2) twoPi_pos'.le
    simpa [finrank_euclideanSpace, smul_eq_mul] using this
  have h5 : ∫ s : V, ‖(𝓕⁻ Bs) s‖ ^ 2 = ∫ s : V, ‖Bs s‖ ^ 2 := by
    have := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ Bs)
    rw [FourierTransform.fourier_fourierInv_eq] at this
    exact this.symm
  have h6 : ∫ s : V, ‖Bs s‖ ^ 2 = ∫ z, ‖b z‖ ^ 2 :=
    (PiLp.volume_preserving_ofLp (Fin m)).integral_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toHomeomorph.measurableEmbedding
      (fun z => ‖b z‖ ^ 2)
  have h7 : ∫ z, ‖b z‖ ^ 2 ∂(spectralMeasure m) = τ⁻¹ ^ m * ∫ z, ‖b z‖ ^ 2 := by
    rw [spectralMeasure, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal twoPi_pos'.le, smul_eq_mul]
  rw [h1, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, h2, h3, h4, h5, h6, h7]
  have hτ : τ ≠ 0 := twoPi_pos'.ne'
  have hτm : τ⁻¹ ^ m * τ ^ m = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hτ)]
  calc (κ : ℝ) * ((τ⁻¹ ^ m) ^ 2 * (τ ^ m * ∫ z, ‖b z‖ ^ 2))
      = (κ : ℝ) * (τ⁻¹ ^ m * (τ⁻¹ ^ m * τ ^ m) * ∫ z, ‖b z‖ ^ 2) := by ring
    _ = (κ : ℝ) * (τ⁻¹ ^ m * ∫ z, ‖b z‖ ^ 2) := by rw [hτm, mul_one]

end Centre

end Langlands.Global
