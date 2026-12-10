import Langlands.Analysis.LocalizedDistributionFourier
import Batteries.Tactic.OpenPrivate

/-! # Fourier inversion for compactly supported smooth tests -/

noncomputable section

open FourierTransform MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform SchwartzMap

set_option autoImplicit false

namespace Langlands.Analysis

section PlaneWaves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}

/-- Finitely many derivatives of a fixed cutoff times a plane wave have a common
polynomial bound in the norm of the covector. -/
theorem exists_norm_iteratedFDeriv_fixedSupportPlaneWaveTest_le
    (χ : 𝓓_{K}(E, ℂ)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ξ : E →L[ℝ] ℝ) (j : ℕ), j ≤ m → ∀ x : E,
      ‖iteratedFDeriv ℝ j (fixedSupportPlaneWaveTest ξ χ : E → ℂ) x‖ ≤
        B * (1 + ‖ξ‖) ^ m := by
  let p := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K
  let B := (Finset.range (m + 1)).sup p χ
  have hB : 0 ≤ B := apply_nonneg _ _
  have hχ (i : ℕ) (hi : i ≤ m) (x : E) : ‖iteratedFDeriv ℝ i χ x‖ ≤ B :=
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
      (Seminorm.le_def.1
        (Finset.le_sup (f := p) (Finset.mem_range_succ_iff.2 hi)) χ)
  refine ⟨(2 : ℝ) ^ m * B, by positivity, fun ξ j hj x ↦ ?_⟩
  have hξ : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  change ‖iteratedFDeriv ℝ j (fun y ↦ planeWave ξ y * χ y) x‖ ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (planeWave ξ) x‖ * ‖iteratedFDeriv ℝ (j - i) χ x‖ :=
      norm_iteratedFDeriv_mul_le (contDiff_planeWave ξ) χ.contDiff x (by simp)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (1 + ‖ξ‖) ^ m * B := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him := (Finset.mem_range_succ_iff.1 hi).trans hj
      gcongr
      · exact (norm_iteratedFDeriv_planeWave_le ξ i x).trans
          ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
            (pow_le_pow_right₀ hξ him))
      · exact hχ _ ((Nat.sub_le _ _).trans hj) x
    _ = (2 : ℝ) ^ j * B * (1 + ‖ξ‖) ^ m := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := by
      gcongr
      norm_num

end PlaneWaves

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Opens E} {K : Compacts E}

open private exists_compact_distribution_bound from Langlands.Analysis.EllipticPlaneWaveDecay
open private fourierCovector norm_fourierCovector
  compactLocalizedDistribution_fourierInv_of_hasCompactSupport from
  Langlands.Analysis.LocalizedDistributionFourier

private theorem exists_norm_compactFourierEvaluation_le (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ)) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξ : E,
      ‖compactFourierEvaluation hK T χ ξ‖ ≤ C * (1 + ‖ξ‖) ^ m := by
  obtain ⟨m, C, hC, hT⟩ := exists_compact_distribution_bound hK T
  obtain ⟨B, hB, hχ⟩ := exists_norm_iteratedFDeriv_fixedSupportPlaneWaveTest_le χ m
  let a := max 1 (2 * Real.pi)
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  refine ⟨m, C * B * a ^ m, by positivity, fun ξ ↦ ?_⟩
  have hξ : 1 + ‖fourierCovector ξ‖ ≤ a * (1 + ‖ξ‖) := by
    rw [norm_fourierCovector, mul_add, mul_one]
    exact add_le_add ha (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  calc
    _ ≤ C * (B * (1 + ‖fourierCovector ξ‖) ^ m) :=
      hT _ _ (by positivity) fun j hj x _ ↦ hχ _ j hj x
    _ ≤ C * (B * (a * (1 + ‖ξ‖)) ^ m) := by gcongr
    _ = _ := by rw [mul_pow]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_schwartz_pairing_bound {H : E → ℂ} (hH : Continuous H)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ ξ, ‖H ξ‖ ≤ C * (1 + ‖ξ‖) ^ m) :
    ∃ (s : Finset (ℕ × ℕ)) (A : ℝ), 0 ≤ A ∧ ∀ g : 𝓢(E, ℂ),
      Integrable (fun ξ ↦ g ξ * H ξ) ∧
      ‖∫ ξ, g ξ * H ξ‖ ≤ A * s.sup (schwartzSeminormFamily ℂ E ℂ) g := by
  let μ : Measure E := volume
  let n := μ.integrablePower
  let r := m + n
  let s := Finset.Iic (r, 0)
  let w (ξ : E) := (1 + ‖ξ‖) ^ (- (n : ℝ))
  have hw : Integrable w μ := Measure.integrable_pow_neg_integrablePower μ
  refine ⟨s, (C * (2 : ℝ) ^ r) * (∫ ξ, w ξ), ?_, fun g ↦ ?_⟩
  · positivity
  let N := s.sup (schwartzSeminormFamily ℂ E ℂ) g
  have hseminorm (ξ : E) : (1 + ‖ξ‖) ^ r * ‖g ξ‖ ≤ (2 : ℝ) ^ r * N := by
    change (1 + ‖ξ‖) ^ r * ‖g ξ‖ ≤ (2 : ℝ) ^ r *
      (Finset.Iic (r, 0)).sup (fun i ↦ SchwartzMap.seminorm ℂ i.1 i.2) g
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (r, 0))
        le_rfl le_rfl g ξ)
  have hdom (ξ : E) : ‖g ξ * H ξ‖ ≤ (C * (2 : ℝ) ^ r * N) * w ξ := by
    dsimp only [w]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀' (by positivity)]
    calc
      _ ≤ (1 + ‖ξ‖) ^ n * (‖g ξ‖ * (C * (1 + ‖ξ‖) ^ m)) := by
        rw [norm_mul]
        gcongr
        exact hbound ξ
      _ = C * ((1 + ‖ξ‖) ^ r * ‖g ξ‖) := by
        dsimp only [r]
        rw [pow_add]
        ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hseminorm ξ) hC
  have hwi := hw.const_mul (C * (2 : ℝ) ^ r * N)
  refine ⟨hwi.mono' (g.continuous.mul hH).aestronglyMeasurable
    (Filter.Eventually.of_forall hdom), ?_⟩
  calc
    _ ≤ ∫ ξ, (C * (2 : ℝ) ^ r * N) * w ξ := norm_integral_le_of_norm_le hwi
      (Filter.Eventually.of_forall hdom)
    _ = _ := by rw [integral_const_mul]; change _ = _ * N; ring

private theorem compactFourierPairing_bound (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ)) :
    ∃ (s : Finset (ℕ × ℕ)) (A : ℝ), 0 ≤ A ∧ ∀ g : 𝓢(E, ℂ),
      Integrable (fun ξ ↦ g ξ * compactFourierEvaluation hK T χ ξ) ∧
      ‖∫ ξ, g ξ * compactFourierEvaluation hK T χ ξ‖ ≤
        A * s.sup (schwartzSeminormFamily ℂ E ℂ) g := by
  obtain ⟨m, C, hC, hbound⟩ := exists_norm_compactFourierEvaluation_le hK T χ
  exact exists_schwartz_pairing_bound (continuous_compactFourierEvaluation hK T χ) m hC hbound

/-- Pair a Schwartz test with the values of a localized distribution on plane
waves. The finite-order compact test bound makes this a continuous functional. -/
def compactFourierPairing (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ)) : 𝓢(E, ℂ) →L[ℂ] ℂ := by
  have hInt (g : 𝓢(E, ℂ)) : Integrable (fun ξ ↦ g ξ * compactFourierEvaluation hK T χ ξ) := by
    obtain ⟨_, _, _, h⟩ := compactFourierPairing_bound hK T χ
    exact (h g).1
  refine SchwartzMap.mkCLMtoNormedSpace (fun f ↦ ∫ ξ, f ξ * compactFourierEvaluation hK T χ ξ)
    (fun f u ↦ by
      simp only [add_apply, add_mul]
      exact integral_add (hInt f) (hInt u))
    (fun a f ↦ by simp only [smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, RingHom.id_apply]) ?_
  obtain ⟨s, A, hA, h⟩ := compactFourierPairing_bound hK T χ
  exact ⟨s, A, hA, fun f ↦ (h f).2⟩

@[simp] theorem compactFourierPairing_apply (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ)) (g : 𝓢(E, ℂ)) :
    compactFourierPairing hK T χ g = ∫ ξ, g ξ * compactFourierEvaluation hK T χ ξ :=
  rfl

/-- A compactly localized distribution applied to an inverse Fourier transform
is the integral of the frequency test against its values on cutoff plane waves. -/
theorem compactLocalizedDistribution_fourierInv (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ)) (g : 𝓢(E, ℂ)) :
    compactLocalizedDistribution hK T χ (𝓕⁻ g) =
      ∫ ξ, g ξ * compactFourierEvaluation hK T χ ξ := by
  let L := compactLocalizedDistribution hK T χ
  let Q := compactFourierPairing hK T χ
  have heq : (fun f : 𝓢(E, ℂ) ↦ L (𝓕⁻ f)) = Q :=
    Continuous.ext_on (dense_hasCompactSupport_schwartz (E := E))
      (L.continuous.comp continuous_fourierInv) Q.continuous
      (fun f hf ↦ compactLocalizedDistribution_fourierInv_of_hasCompactSupport hK T χ f hf)
  exact congrFun heq g

/-- Evaluate a compactly localized Schwartz function by integrating its Fourier
transform against the localized plane-wave evaluations. -/
theorem compactLocalizedDistribution_eq_integral_fourier (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ)) (f : 𝓢(E, ℂ)) :
    compactLocalizedDistribution hK T χ f =
      ∫ ξ, (𝓕 f) ξ * compactFourierEvaluation hK T χ ξ := by
  simpa only [fourierInv_fourier_eq] using
    compactLocalizedDistribution_fourierInv hK T χ (𝓕 f)

end Fourier

end Langlands.Analysis
