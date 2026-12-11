import Langlands.Analysis.CompactTranslationDerivative
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Square-integrable inputs to compact left kernel operators -/

set_option autoImplicit false

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace Langlands.Analysis

variable {K V : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (μ : Measure K) [IsFiniteMeasure μ]

omit [T2Space K] in
private theorem integral_norm_le_toLp (u : C(K, V)) :
    ∫ k, ‖u k‖ ∂μ ≤
      (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal *
        ‖ContinuousMap.toLp (E := V) 2 μ ℂ u‖ := by
  have hu : MemLp u 2 μ := ContinuousMap.memLp (p := 2) μ ℂ u
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) hu.aestronglyMeasurable
  have hfinite : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hfinite) h
  rw [← lpNorm_one_eq_integral_norm hu.aestronglyMeasurable, ← toReal_eLpNorm, Lp.norm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ u)]
  simpa only [ENNReal.toReal_mul, mul_comm] using he

variable [Group K] [IsTopologicalGroup K] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  [CompleteSpace V] {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T]
  (ν : Measure T) [IsFiniteMeasure ν] {a : T → K} (ha : Continuous a)
  {ψ : T → ℂ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ᵐ t ∂ν, ‖ψ t‖ ≤ M)

/-- The continuous-function-valued Bochner integral of weighted inverse left translations. -/
def compactLeftKernelIntegral (u : C(K, V)) :
    C(K, V) := ∫ t, ψ t • compactLeftTranslate (a t)⁻¹ u ∂ν

include ha hψ hM

omit [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [CompleteSpace V] in
private theorem integrable_compactLeftKernel (u : C(K, V)) :
    Integrable (fun t => ψ t • compactLeftTranslate (a t)⁻¹ u) ν := by
  refine ⟨(hψ.smul (continuous_compactLeftTranslate.comp
    (ha.inv.prodMk continuous_const))).aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_bounded (C := M * ‖u‖) ?_
  filter_upwards [hM] with t ht
  rw [norm_smul]
  refine mul_le_mul ht ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr ?_)
    (norm_nonneg _) ((norm_nonneg _).trans ht)
  intro k
  exact u.norm_coe_le_norm _

private theorem norm_compactLeftKernelIntegral_le (c : ℝ≥0∞)
    (hc : c ≠ ⊤) (hvol : ν.map a ≤ c • μ) (hM₀ : 0 ≤ M) (u : C(K, V)) :
    ‖compactLeftKernelIntegral ν (a := a) (ψ := ψ) u‖ ≤
      (M * c.toReal) * ∫ k, ‖u k‖ ∂μ := by
  have hnonneg : 0 ≤ (M * c.toReal) * ∫ k, ‖u k‖ ∂μ := by
    exact mul_nonneg (mul_nonneg hM₀ ENNReal.toReal_nonneg)
      (integral_nonneg fun _ => norm_nonneg _)
  apply (ContinuousMap.norm_le _ hnonneg).mpr
  intro k
  have hu : Continuous (fun x : K => ‖u (x⁻¹ * k)‖) :=
    (u.continuous.comp (continuous_inv.mul continuous_const)).norm
  have hui : Integrable (fun x : K => ‖u (x⁻¹ * k)‖) (c • μ) :=
    (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure hc
  let g (t : T) := ‖u ((a t)⁻¹ * k)‖
  have hgi : Integrable g ν := by
    exact (integrable_map_measure hu.aestronglyMeasurable ha.measurable.aemeasurable).mp
      (hui.mono_measure hvol)
  have heval :
      compactLeftKernelIntegral ν (a := a) (ψ := ψ) u k =
        ∫ t, ψ t • u ((a t)⁻¹ * k) ∂ν := by
    simpa only [compactLeftKernelIntegral, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
      compactLeftTranslate_apply]
      using ((ContinuousMap.evalCLM ℂ (M := V) k).integral_comp_comm
        (integrable_compactLeftKernel ν ha hψ hM u)).symm
  rw [heval]
  calc
    _ ≤ ∫ t, M * g t ∂ν := by
      apply norm_integral_le_of_norm_le (hgi.const_mul M)
      filter_upwards [hM] with t ht
      exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    _ = M * ∫ x, ‖u (x⁻¹ * k)‖ ∂(ν.map a) := by
      rw [integral_const_mul, integral_map ha.measurable.aemeasurable hu.aestronglyMeasurable]
    _ ≤ M * ∫ x, ‖u (x⁻¹ * k)‖ ∂(c • μ) := by
      exact mul_le_mul_of_nonneg_left
        (integral_mono_measure hvol (Eventually.of_forall fun _ => norm_nonneg _) hui) hM₀
    _ = _ := by
      rw [integral_smul_measure, smul_eq_mul, ← mul_assoc]
      congr 1
      exact (integral_inv_eq_self (fun x : K => ‖u (x * k)‖) μ).trans
        (integral_mul_right_eq_self (μ := μ) (fun x : K => ‖u x‖) k)

/-- A bounded continuous weight in a finite-measure parametrization whose
pushforward is dominated by compact Haar measure gives a continuous linear
operator from square-integrable functions to continuous functions. -/
theorem exists_compactLeftKernelL2 [μ.WeaklyRegular] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hvol : ν.map a ≤ c • μ) :
    ∃ S : Lp V 2 μ →L[ℂ] C(K, V), ∀ u : C(K, V),
      S (ContinuousMap.toLp (E := V) 2 μ ℂ u) =
        ∫ t, ψ t • compactLeftTranslate (a t)⁻¹ u ∂ν := by
  let F : C(K, V) →ₗ[ℂ] C(K, V) :=
    { toFun := compactLeftKernelIntegral ν (a := a) (ψ := ψ)
      map_add' := fun u v => by
        unfold compactLeftKernelIntegral
        rw [← integral_add (integrable_compactLeftKernel ν ha hψ hM u)
          (integrable_compactLeftKernel ν ha hψ hM v)]
        congr 1
        funext t
        ext k
        simp [smul_add]
      map_smul' := fun b u => by
        simp only [compactLeftKernelIntegral, RingHom.id_apply, ← integral_smul]
        congr 1
        funext t
        ext k
        simp [smul_comm (ψ t) b] }
  let J := (ContinuousMap.toLp (E := V) 2 μ ℂ).toLinearMap
  let A := (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal
  have hd : DenseRange J := ContinuousMap.toLp_denseRange V μ ℂ (by norm_num)
  have hbound : ∃ C, ∀ u, ‖F u‖ ≤ C * ‖J u‖ := by
    let M' := max M 0
    have hM' : ∀ᵐ t ∂ν, ‖ψ t‖ ≤ M' := hM.mono fun _ ht => ht.trans (le_max_left _ _)
    refine ⟨(M' * c.toReal) * A, fun u => ?_⟩
    change ‖compactLeftKernelIntegral ν (a := a) (ψ := ψ) u‖ ≤ _
    rw [mul_assoc]
    exact (norm_compactLeftKernelIntegral_le μ ν ha hψ hM' c hc hvol
      (le_max_right _ _) u).trans
      (mul_le_mul_of_nonneg_left (integral_norm_le_toLp μ u)
        (mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg))
  exact ⟨F.extendOfNorm J, fun u => LinearMap.extendOfNorm_eq hd hbound u⟩

end Langlands.Analysis
