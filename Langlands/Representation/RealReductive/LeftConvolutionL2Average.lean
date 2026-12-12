import Langlands.Analysis.LocalConvolutionContinuity
import Langlands.Representation.RealReductive.SmoothLeftConvolutionL2

/-! # The translation average and the smooth convolution representative -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

local notation "H" => Lp ℂ 2 μ

/-- Averaging the left regular orbit against a smooth compactly supported weight. -/
def leftConvolutionL2Average (κ : R.smoothTestFunctions) (v : H) : H :=
  ∫ g, (κ : G → ℂ) g • leftTranslateL2 μ g v ∂μ

theorem integrable_leftConvolutionL2Average_integrand (κ : R.smoothTestFunctions) (v : H) :
    Integrable (fun g => (κ : G → ℂ) g • leftTranslateL2 μ g v) μ := by
  let := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  have ho : Continuous (fun g => leftTranslateL2 μ g v) :=
    continuous_leftTranslate_lp μ v
  exact (κ.2.1.continuous.smul ho).integrable_of_hasCompactSupport κ.2.2.smul_right

theorem map_leftConvolutionL2Average (T : H →L[ℂ] H)
    (hT : ∀ g v, T (leftTranslateL2 μ g v) = leftTranslateL2 μ g (T v))
    (κ : R.smoothTestFunctions) (v : H) :
    T (R.leftConvolutionL2Average μ κ v) = R.leftConvolutionL2Average μ κ (T v) := by
  simp only [leftConvolutionL2Average,
    ← T.integral_comp_comm (R.integrable_leftConvolutionL2Average_integrand μ κ v), map_smul, hT]

omit [μ.Regular] in
include R in
private theorem integrable_L2_of_ae_compactSupport {K : Set G} (hK : IsCompact K)
    (v : H) (hv : ∀ᵐ y ∂μ, y ∉ K → v y = 0) : Integrable (v : G → ℂ) μ := by
  let := R.t2Space
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hi : Integrable (K.indicator (v : G → ℂ)) μ := (integrable_indicator_iff hK.measurableSet).2
    (((Lp.memLp v).restrict K).integrable (by norm_num))
  apply hi.congr
  filter_upwards [hv] with y hy
  by_cases hx : y ∈ K
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hy hx]

omit [μ.Regular] in
private theorem integrable_translationPairing (κ f : R.smoothTestFunctions)
    (v : G → ℂ) (hvm : StronglyMeasurable v) (hv : Integrable v μ) :
    Integrable (fun p : G × G => (κ : G → ℂ) p.1 * v (p.1⁻¹ * p.2) *
      star ((f : G → ℂ) p.2)) (μ.prod μ) := by
  let := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let := R.secondCountableTopology
  let F (k x : G) : ℂ := (κ : G → ℂ) k * v (k⁻¹ * x) * star ((f : G → ℂ) x)
  have hFm : AEStronglyMeasurable (uncurry F) (μ.prod μ) := by
    apply Measurable.aestronglyMeasurable
    exact ((κ.2.1.continuous.measurable.comp measurable_fst).mul
      (hvm.measurable.comp (measurable_fst.inv.mul measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (f.2.1.continuous.measurable.comp measurable_snd))
  obtain ⟨C, hC⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  have hbound (k x : G) : ‖F k x‖ ≤ (‖(κ : G → ℂ) k‖ * C) * ‖v (k⁻¹ * x)‖ := by
    rw [show ‖F k x‖ = ‖(κ : G → ℂ) k‖ * ‖v (k⁻¹ * x)‖ * ‖(f : G → ℂ) x‖ by
      simp [F]]
    rw [mul_right_comm _ C]
    exact mul_le_mul_of_nonneg_left (hC x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hFi (k : G) : Integrable (fun x => F k x) μ := by
    have hshift : StronglyMeasurable (fun x => v (k⁻¹ * x)) :=
      hvm.comp_measurable (measurable_const.mul measurable_id)
    have hm : StronglyMeasurable (F k) :=
      (hshift.const_mul ((κ : G → ℂ) k)).mul
        (Complex.continuous_conj.comp f.2.1.continuous).stronglyMeasurable
    exact ((hv.comp_mul_left k⁻¹).norm.const_mul _).mono' hm.aestronglyMeasurable
      (Eventually.of_forall (hbound k))
  refine (integrable_prod_iff hFm).2 ⟨Eventually.of_forall hFi, ?_⟩
  have hk : Integrable (κ : G → ℂ) μ :=
    κ.2.1.continuous.integrable_of_hasCompactSupport κ.2.2
  apply (hk.norm.const_mul (C * ∫ x, ‖v x‖ ∂μ)).mono' hFm.norm.integral_prod_right'
  exact Eventually.of_forall fun k => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, (‖(κ : G → ℂ) k‖ * C) * ‖v (k⁻¹ * x)‖ ∂μ :=
        integral_mono (hFi k).norm ((hv.comp_mul_left k⁻¹).norm.const_mul _) (hbound k)
      _ = _ := by
        rw [integral_const_mul, integral_mul_left_eq_self (fun x => ‖v x‖) k⁻¹]
        ring

variable [μ.IsInvInvariant]

omit [μ.Regular] in
theorem smoothLeftConvolutionL2_eq_leftOrbitIntegral (κ : R.smoothTestFunctions) (v : H) (x : G) :
    R.smoothLeftConvolutionL2 μ κ v x = ∫ g, (κ : G → ℂ) g * v (g⁻¹ * x) ∂μ := by
  let f (g : G) := (κ : G → ℂ) g * v (g⁻¹ * x)
  calc
    _ = ∫ y, f (x * y⁻¹) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp [f, mul_inv_rev, mul_assoc]
    _ = ∫ y, f (x * y) ∂μ := integral_inv_eq_self (fun y => f (x * y)) μ
    _ = _ := integral_mul_left_eq_self f x

theorem leftConvolutionL2Average_eq_smoothTestToL2 (κ : R.smoothTestFunctions) (v : H)
    {K : Set G} (hK : IsCompact K) (hv : ∀ᵐ y ∂μ, y ∉ K → v y = 0) :
    ∃ f : R.smoothTestFunctions, (f : G → ℂ) = R.smoothLeftConvolutionL2 μ κ v ∧
      R.leftConvolutionL2Average μ κ v = R.smoothTestToL2 μ f := by
  let := R.t2Space
  let := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let := R.secondCountableTopology
  let f : R.smoothTestFunctions :=
    ⟨R.smoothLeftConvolutionL2 μ κ v, R.contMDiff_smoothLeftConvolutionL2 μ κ v,
      (κ.2.2.isCompact.mul hK).of_isClosed_subset (isClosed_tsupport _)
        (R.tsupport_smoothLeftConvolutionL2_subset μ κ v hK hv)⟩
  refine ⟨f, rfl, ?_⟩
  let d := R.smoothTestToL2 μ
  apply ext_inner_left ℂ
  intro u
  refine (R.denseRange_smoothTestToL2 μ).induction_on
    (p := fun u => ⟪u, R.leftConvolutionL2Average μ κ v⟫_ℂ = ⟪u, d f⟫_ℂ) u
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro w
  let q := (Lp.aestronglyMeasurable v).mk v
  have hq : (v : G → ℂ) =ᵐ[μ] q := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hqi := (R.integrable_L2_of_ae_compactSupport μ hK v hv).congr hq
  let F (g x : G) : ℂ := (κ : G → ℂ) g * q (g⁻¹ * x) * star ((w : G → ℂ) x)
  have hF : Integrable (uncurry F) (μ.prod μ) :=
    R.integrable_translationPairing μ κ w q (Lp.aestronglyMeasurable v).stronglyMeasurable_mk hqi
  have horbit (g : G) : (leftTranslateL2 μ g v : G → ℂ) =ᵐ[μ] fun x => q (g⁻¹ * x) :=
    (Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_left μ g⁻¹)).trans
      ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hq)
  have hinner (g : G) : ⟪d w, (κ : G → ℂ) g • leftTranslateL2 μ g v⟫_ℂ =
      ∫ x, F g x ∂μ := by
    rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [horbit g, R.smoothTestToL2_ae_eq μ w] with x hx hw
    rw [RCLike.inner_apply, hx, hw]
    exact (mul_assoc _ _ _).symm
  have hkernel (x : G) : ∫ g, F g x ∂μ =
      (f : G → ℂ) x * star ((w : G → ℂ) x) := by
    change (∫ g, (κ : G → ℂ) g * q (g⁻¹ * x) * star ((w : G → ℂ) x) ∂μ) = _
    rw [integral_mul_const]
    congr 1
    rw [show (f : G → ℂ) x = R.smoothLeftConvolutionL2 μ κ v x from rfl,
      R.smoothLeftConvolutionL2_eq_leftOrbitIntegral]
    apply integral_congr_ae
    have hp : MeasurePreserving (fun g : G => g⁻¹ * x) μ μ := by
      simpa only [Function.comp_def, mul_inv_rev, inv_inv] using
        (Measure.measurePreserving_inv μ).comp (measurePreserving_mul_left μ x⁻¹)
    filter_upwards [hp.quasiMeasurePreserving.ae_eq_comp hq] with g hg
    exact congrArg ((κ : G → ℂ) g * ·) hg.symm
  rw [leftConvolutionL2Average, ← integral_inner (R.integrable_leftConvolutionL2Average_integrand μ κ v),
    R.inner_smoothTestToL2]
  calc
    _ = ∫ g, ∫ x, F g x ∂μ ∂μ := integral_congr_ae (Eventually.of_forall hinner)
    _ = ∫ x, ∫ g, F g x ∂μ ∂μ := integral_integral_swap hF
    _ = _ := integral_congr_ae (Eventually.of_forall hkernel)

end Langlands.RealReductive.RealReductiveGroup
