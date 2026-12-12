import Langlands.Analysis.GramFieldL2Realization
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Bounded real multiplication on `L²` -/

noncomputable section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem memLp_complex_weight (f : Z →ᵇ ℝ) :
    MemLp (fun z => (f z : ℂ)) ∞ μ := by
  have hf : Continuous (fun z => (f z : ℂ)) := Complex.continuous_ofReal.comp f.continuous
  refine memLp_top_of_bound hf.aestronglyMeasurable ‖f‖ (ae_of_all _ fun z => ?_)
  rw [Complex.norm_real]
  exact f.norm_coe_le_norm z

private def realMulL2 (f : Z →ᵇ ℝ) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  mulL2 μ ((memLp_complex_weight μ f).toLp (fun z => (f z : ℂ)))

private theorem realMulL2_ae_eq (f : Z →ᵇ ℝ) (u : Lp E 2 μ) :
    realMulL2 μ f u =ᵐ[μ] fun z => f z • u z := by
  filter_upwards [mulL2_ae_eq μ ((memLp_complex_weight μ f).toLp (fun z => (f z : ℂ))) u,
    (memLp_complex_weight μ f).coeFn_toLp] with z h₁ h₂
  change mulL2 μ ((memLp_complex_weight μ f).toLp _) u z = _
  rw [h₁, h₂]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

private theorem norm_realMulL2_le (f : Z →ᵇ ℝ) :
    ‖realMulL2 (E := E) μ f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [realMulL2_ae_eq μ f u] with z hz
  rw [hz, norm_smul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (norm_nonneg (u z))

private def realMulL2Linear : (Z →ᵇ ℝ) →ₗ[ℝ] (Lp E 2 μ →L[ℂ] Lp E 2 μ) where
  toFun := realMulL2 μ
  map_add' f g := by
    ext u : 1
    apply Lp.ext
    filter_upwards [realMulL2_ae_eq μ (f + g) u, realMulL2_ae_eq μ f u,
      realMulL2_ae_eq μ g u, Lp.coeFn_add (realMulL2 μ f u) (realMulL2 μ g u)] with z hfg hf hg h
    change realMulL2 μ (f + g) u z = (realMulL2 μ f u + realMulL2 μ g u) z
    rw [hfg, h, Pi.add_apply, hf, hg]
    exact add_smul (f z) (g z) (u z)
  map_smul' c f := by
    ext u : 1
    apply Lp.ext
    filter_upwards [realMulL2_ae_eq μ (c • f) u, realMulL2_ae_eq μ f u,
      Lp.coeFn_smul c (realMulL2 μ f u)] with z hcf hf h
    change realMulL2 μ (c • f) u z = (c • realMulL2 μ f u) z
    rw [hcf, h, Pi.smul_apply, hf]
    exact mul_smul c (f z) (u z)

/-- Real bounded continuous weights act by multiplication on `L²`. -/
def boundedRealMulL2 : (Z →ᵇ ℝ) →L[ℝ] (Lp E 2 μ →L[ℂ] Lp E 2 μ) :=
  LinearMap.mkContinuous (σ := RingHom.id ℝ) (F := Lp E 2 μ →L[ℂ] Lp E 2 μ)
    (realMulL2Linear (E := E) μ) 1 fun f => by
    change ‖realMulL2 (E := E) μ f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using norm_realMulL2_le (E := E) μ f

theorem boundedRealMulL2_ae_eq (f : Z →ᵇ ℝ) (u : Lp E 2 μ) :
    boundedRealMulL2 μ f u =ᵐ[μ] fun z => f z • u z :=
  realMulL2_ae_eq μ f u

theorem norm_boundedRealMulL2_apply_le (f : Z →ᵇ ℝ) :
    ‖boundedRealMulL2 (E := E) μ f‖ ≤ ‖f‖ := by
  change ‖realMulL2 (E := E) μ f‖ ≤ ‖f‖
  exact norm_realMulL2_le (E := E) μ f

theorem isSymmetric_boundedRealMulL2 (f : Z →ᵇ ℝ) :
    (boundedRealMulL2 (E := E) μ f).IsSymmetric := by
  intro u v
  change ⟪boundedRealMulL2 μ f u, v⟫_ℂ = ⟪u, boundedRealMulL2 μ f v⟫_ℂ
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedRealMulL2_ae_eq μ f u, boundedRealMulL2_ae_eq μ f v] with z hu hv
  rw [hu, hv, inner_smul_left_eq_smul, inner_smul_right_eq_smul]

private theorem weightedInner_ae_eq (f : Z →ᵇ ℝ) (u v : Lp E 2 μ) :
    (fun z => RCLike.re ⟪boundedRealMulL2 μ f u z, v z⟫_ℂ) =ᵐ[μ]
      fun z => f z * RCLike.re ⟪u z, v z⟫_ℂ := by
  filter_upwards [boundedRealMulL2_ae_eq μ f u] with z hz
  rw [hz, inner_smul_left_eq_smul, RCLike.smul_re]

theorem integrable_boundedRealMulL2_inner (f : Z →ᵇ ℝ) (u v : Lp E 2 μ) :
    Integrable (fun z => f z * RCLike.re ⟪u z, v z⟫_ℂ) μ :=
  ((RCLike.reCLM (K := ℂ)).integrable_comp (L2.integrable_inner (𝕜 := ℂ) _ _)).congr
    (weightedInner_ae_eq μ f u v)

theorem re_inner_boundedRealMulL2 (f : Z →ᵇ ℝ) (u v : Lp E 2 μ) :
    RCLike.re ⟪boundedRealMulL2 μ f u, v⟫_ℂ =
      ∫ z, f z * RCLike.re ⟪u z, v z⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  change RCLike.reCLM (K := ℂ) (∫ z, ⟪boundedRealMulL2 μ f u z, v z⟫_ℂ ∂μ) = _
  rw [← (RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) _ _)]
  exact integral_congr_ae (weightedInner_ae_eq μ f u v)

theorem reApplyInnerSelf_boundedRealMulL2 (f : Z →ᵇ ℝ) (u : Lp E 2 μ) :
    (boundedRealMulL2 μ f).reApplyInnerSelf u = ∫ z, f z * ‖u z‖ ^ 2 ∂μ := by
  unfold ContinuousLinearMap.reApplyInnerSelf
  rw [re_inner_boundedRealMulL2]
  simp only [← norm_sq_eq_re_inner]

theorem isPositive_boundedRealMulL2 (f : Z →ᵇ ℝ) (hf : ∀ z, 0 ≤ f z) :
    (boundedRealMulL2 (E := E) μ f).IsPositive := by
  refine ⟨isSymmetric_boundedRealMulL2 μ f, fun u => ?_⟩
  rw [reApplyInnerSelf_boundedRealMulL2]
  exact integral_nonneg fun z => mul_nonneg (hf z) (sq_nonneg _)

theorem reApplyInnerSelf_boundedRealMulL2_eq_zero_iff (f : Z →ᵇ ℝ) (hf : ∀ z, 0 ≤ f z)
    (u : Lp E 2 μ) :
    (boundedRealMulL2 μ f).reApplyInnerSelf u = 0 ↔ ∀ᵐ z ∂μ, 0 < f z → u z = 0 := by
  have hi : Integrable (fun z => f z * ‖u z‖ ^ 2) μ := by
    simpa only [← norm_sq_eq_re_inner] using integrable_boundedRealMulL2_inner μ f u u
  rw [reApplyInnerSelf_boundedRealMulL2,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => mul_nonneg (hf z) (sq_nonneg _)) hi]
  constructor
  · intro h
    filter_upwards [h] with z hz hpos
    have hn : ‖u z‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hpos.ne'
    exact norm_eq_zero.mp (by nlinarith)
  · intro h
    filter_upwards [h] with z hz
    rcases (hf z).eq_or_lt with hz₀ | hpos
    · simp [← hz₀]
    · simp [hz hpos]

end Langlands.Analysis
