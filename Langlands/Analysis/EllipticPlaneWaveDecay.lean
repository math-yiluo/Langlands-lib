import Langlands.Analysis.EllipticPlaneWaveTests
import Langlands.Analysis.FixedSupportTestFamily
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Rapid decay of localized elliptic solutions on plane waves -/

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Params" => (Dual × ℝ) × E

private theorem scaledPlaneWaveJet_const (ξ : Dual) (ε : ℝ) (c : ℂ)
    (k : ℕ) (v : Fin k → E) :
    scaledPlaneWaveJet ξ ε (fun _ ↦ c) k v = fun _ ↦
      Complex.I ^ k * (∏ j, (ξ (v j) : ℂ)) * c := by
  induction k with
  | zero => simp [scaledPlaneWaveJet]
  | succ k ih =>
    funext x
    rw [scaledPlaneWaveJet]
    simp [ih (Fin.tail v)]
    rw [Fin.prod_univ_succ, pow_succ]
    simp only [Fin.tail]
    ring

theorem iteratedFDeriv_planeWave_apply (ξ : Dual) (k : ℕ) (v : Fin k → E) (x : E) :
    iteratedFDeriv ℝ k (planeWave ξ) x v =
      Complex.I ^ k * (∏ j, (ξ (v j) : ℂ)) * planeWave ξ x := by
  have h := iteratedFDeriv_planeWave_mul ξ (ε := 1) one_ne_zero
    (u := fun _ ↦ (1 : ℂ)) contDiff_const k v x
  simp only [inv_one, one_smul, mul_one, Complex.ofReal_one, one_pow, one_mul,
    scaledPlaneWaveJet_const] at h
  linear_combination h

theorem norm_iteratedFDeriv_planeWave_le (ξ : Dual) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (planeWave ξ) x‖ ≤ ‖ξ‖ ^ k := by
  refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (norm_nonneg _) _) fun v ↦ ?_
  rw [iteratedFDeriv_planeWave_apply, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow,
    one_mul, norm_planeWave, mul_one, norm_prod]
  calc
    (∏ j, ‖(ξ (v j) : ℂ)‖) ≤ ∏ j, ‖ξ‖ * ‖v j‖ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [Complex.norm_real]
        exact ξ.le_opNorm (v j)
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

variable {Ω : Opens E} {K : Compacts E}

/-- Evaluate a distribution on a fixed test multiplied by a plane wave. -/
def compactPlaneWaveEvaluation (hK : (K : Set E) ⊆ Ω) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (u : 𝓓_{K}(E, ℂ)) (ξ : Dual) : ℂ :=
  T (TestFunction.ofSupportedIn hK (fixedSupportPlaneWaveTest ξ u))

theorem continuous_compactPlaneWaveEvaluation (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (u : 𝓓_{K}(E, ℂ)) :
    Continuous (compactPlaneWaveEvaluation hK T u) := by
  have hH : ContDiff ℝ ∞ (fun q : Dual × E ↦ planeWave q.1 q.2 * u q.2) := by
    unfold planeWave
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.clm_apply contDiff_snd))).cexp.mul (u.contDiff.comp contDiff_snd)
  have h := continuousOn_fixedSupportTestFamily hH (s := univ)
    (fun ξ ↦ fixedSupportPlaneWaveTest ξ u) (fun _ _ _ ↦ rfl)
  rw [continuousOn_univ] at h
  exact T.continuous.comp ((TestFunction.ofSupportedInCLM ℂ hK).continuous.comp h)

private theorem exists_compact_distribution_bound (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f : E → ℂ) x‖ ≤ B) →
        ‖T (TestFunction.ofSupportedIn hK f)‖ ≤ C * B := by
  let L : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.comp (TestFunction.ofSupportedInCLM ℂ hK)
  let q := (normSeminorm ℂ ℂ).comp L.toLinearMap
  let p := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K) q (continuous_norm.comp L.continuous)
  refine ⟨s.sup id, C, C.coe_nonneg, fun f B hB hf ↦ ?_⟩
  exact (hC f).trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hB fun j hj ↦
    (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hB j f).2 (hf j (Finset.le_sup (f := id) hj)))
    C.coe_nonneg)

private theorem norm_iteratedFDeriv_planeWave_mul_le (ξ : Dual) (hξ : ‖ξ‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {u : E → ℂ} (hu : ContDiff ℝ ∞ u)
    {m : ℕ} (j : ℕ) (hj : j ≤ m) (x : E) {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ i ≤ m, ‖iteratedFDeriv ℝ i u x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y ↦ planeWave (ε⁻¹ • ξ) y * u y) x‖ ≤
      (2 : ℝ) ^ m * B * (ε⁻¹) ^ m := by
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hnorm : ‖ε⁻¹ • ξ‖ = ε⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), hξ, mul_one]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (planeWave (ε⁻¹ • ξ)) x‖ * ‖iteratedFDeriv ℝ (j - i) u x‖ :=
      norm_iteratedFDeriv_mul_le (contDiff_planeWave _) hu x (by simp)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (ε⁻¹) ^ m * B := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
      have hW := norm_iteratedFDeriv_planeWave_le (ε⁻¹ • ξ) i x
      rw [hnorm] at hW
      gcongr
      · exact hW.trans (pow_le_pow_right₀ hinv hi')
      · exact hderiv _ ((Nat.sub_le _ _).trans hj)
    _ = (2 : ℝ) ^ j * B * (ε⁻¹) ^ m := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) hB)
      (pow_nonneg (inv_nonneg.mpr hε.le) _)

namespace CoordinateScalarOperator

variable [FiniteDimensional ℝ E] {d r : ℕ} (D : CoordinateScalarOperator E d r)

/-- The localized evaluation on plane waves decays to every polynomial order
for a solution of the transpose equation on an elliptic compact set. -/
theorem rapidDecay_compactPlaneWaveEvaluation
    (hD : ∀ k w, ContDiff ℝ ∞ (D.coefficient k w)) (hK : (K : Set E) ⊆ Ω)
    (hEll : D.IsEllipticOn K) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (hT : ∀ f : 𝓓_{K}(E, ℂ), T (D.testAction (fun k w ↦ (hD k w).contDiffOn)
      (TestFunction.ofSupportedIn hK f)) = 0)
    (u : 𝓓_{K}(E, ℂ)) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : Dual, 1 ≤ ‖ζ‖ →
      ‖ζ‖ ^ l * ‖compactPlaneWaveEvaluation hK T u ζ‖ ≤ C := by
  obtain ⟨m, C, hC, hbound⟩ := exists_compact_distribution_bound hK T
  obtain ⟨a, ha, hInv⟩ := D.exists_smooth_inverse_planeWaveSymbol K.isCompact hD hEll
  let n := l + m
  let A := D.planeWaveRemainderAmplitude a u n
  have hA : ContDiff ℝ ∞ A := D.contDiff_planeWaveRemainderAmplitude hD ha u.contDiff n
  let S : Set Params :=
    (Metric.sphere (0 : Dual) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (K : Set E)
  have hS : IsCompact S := ((isCompact_sphere _ _).prod isCompact_Icc).prod K.isCompact
  have h (j : ℕ) : ∃ B : ℝ, ∀ q ∈ S,
      ‖iteratedFDeriv ℝ j (fun y ↦ A (q.1, y)) q.2‖ ≤ B :=
    hS.exists_bound_of_continuousOn (continuous_iteratedFDeriv_snd hA j).continuousOn
  choose b hb using h
  let B : ℝ := ∑ j ∈ Finset.range (m + 1), max 0 (b j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hbB (j : ℕ) (hj : j ≤ m) : b j ≤ B :=
    (le_max_right _ _).trans (Finset.single_le_sum
      (f := fun i ↦ max 0 (b i)) (fun _ _ ↦ le_max_left _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  refine ⟨C * ((2 : ℝ) ^ m * B), by positivity, fun ζ hζ ↦ ?_⟩
  let ρ := ‖ζ‖
  have hρ : 0 < ρ := zero_lt_one.trans_le hζ
  let ε := ρ⁻¹
  have hε : 0 < ε := inv_pos.mpr hρ
  have hε₁ : ε ≤ 1 := (inv_le_one₀ hρ).2 hζ
  let ξ := ε • ζ
  have hξ : ‖ξ‖ = 1 := by
    rw [show ξ = ε • ζ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact inv_mul_cancel₀ hρ.ne'
  have hfreq : ε⁻¹ • ξ = ζ := by
    rw [show ξ = ε • ζ from rfl, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  let v := D.planeWaveRemainderTest hD ha u n ξ ε
  let f := fixedSupportPlaneWaveTest (ε⁻¹ • ξ) v
  have hest := hbound f ((2 : ℝ) ^ m * B * (ε⁻¹) ^ m) (by positivity)
    (fun j hj x hx ↦ norm_iteratedFDeriv_planeWave_mul_le ξ hξ hε hε₁ v.contDiff j hj x hB
      (fun i hi ↦ (hb i ((ξ, ε), x)
        ⟨⟨by simpa using hξ, ⟨hε.le, hε₁⟩⟩, hx⟩).trans (hbB i hi)))
  have heval := D.eval_planeWaveTest_eq_pow_mul_remainder hD hK T hT ha u n ξ
    (hInv ξ hξ) hε.ne'
  have heq : compactPlaneWaveEvaluation hK T u ζ =
      (-(ε : ℂ)) ^ n * T (TestFunction.ofSupportedIn hK f) :=
    (congrArg (compactPlaneWaveEvaluation hK T u) hfreq).symm.trans heval
  rw [heq, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hε]
  calc
    _ ≤ ρ ^ l * (ε ^ n * (C * ((2 : ℝ) ^ m * B * (ε⁻¹) ^ m))) := by
      gcongr
    _ = C * ((2 : ℝ) ^ m * B) := by
      simp only [n, ε, inv_inv, pow_add, inv_pow]
      field_simp [hρ.ne']

end CoordinateScalarOperator

end Langlands.Analysis
