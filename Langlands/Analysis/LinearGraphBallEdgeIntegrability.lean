import Langlands.Analysis.LinearGraphBallBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrability of a simple pole along a ball edge -/

noncomputable section

open Complex Filter MeasureTheory MeasureTheory.Measure Metric Set

set_option autoImplicit false

namespace Langlands.Analysis

private def invSqrtAbsSub (s r : ℝ) : ℝ := (√|r - s|)⁻¹

private theorem measurable_invSqrtAbsSub (s : ℝ) : Measurable (invSqrtAbsSub s) := by
  unfold invSqrtAbsSub
  fun_prop

private theorem integrableOn_Icc_invSqrtAbsSub (s : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (invSqrtAbsSub s) (Icc a b) := by
  have hlocal : LocallyIntegrable (invSqrtAbsSub 0) volume := by
    refine locallyIntegrable_of_norm_le_rpow (μ := volume) (C := 1) (α := 1 / 2)
      (by simp) (by simp; norm_num) (Eventually.of_forall fun r => ?_)
      (measurable_invSqrtAbsSub 0).aestronglyMeasurable
    rw [invSqrtAbsSub, sub_zero, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _), Real.norm_eq_abs, one_mul]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (sub_le_sub_right hab s)).2
    (hlocal.integrableOn_isCompact isCompact_Icc)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1
  simpa only [invSqrtAbsSub, sub_zero, sub_add_cancel] using! hi.comp_sub_right s

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private theorem integrableOn_ball_invSqrtNormSub (μ : Measure W) [IsAddHaarMeasure μ]
    (s : ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun w : W => invSqrtAbsSub s ‖w‖) (ball 0 T) μ := by
  by_cases h : Nontrivial W
  · let := h
    rw [integrableOn_fun_norm_addHaar μ]
    let n := Module.finrank ℝ W - 1
    have hbase := (integrableOn_Icc_invSqrtAbsSub s hT.le).mono_set Ioo_subset_Icc_self
    refine (hbase.const_mul (T ^ n)).mono' ?_ ?_
    · exact (continuous_id.pow n).measurable.smul (measurable_invSqrtAbsSub s)
        |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      change ‖r ^ n * invSqrtAbsSub s r‖ ≤ T ^ n * invSqrtAbsSub s r
      have hnonneg : 0 ≤ invSqrtAbsSub s r := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) hnonneg)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le _) hnonneg
  · let := not_nontrivial_iff_subsingleton.mp h
    have hconst : IntegrableOn (fun _ : W => invSqrtAbsSub s 0) (ball 0 T) μ :=
      integrableOn_const (measure_ball_lt_top.ne)
    refine hconst.congr_fun (fun w _ => ?_) measurableSet_ball
    rw [Subsingleton.elim w 0, norm_zero]

private theorem integrableOn_closedBall_invSqrtGraphNormSub (μ : Measure W)
    [IsAddHaarMeasure μ] (ℓ : W →L[ℝ] ℝ) (s R : ℝ) :
    IntegrableOn (fun w : W => invSqrtAbsSub s ‖linearHeightGraph ℓ w‖) (closedBall 0 R) μ := by
  have hinj : Function.Injective (linearHeightGraph ℓ) := by
    intro x y h
    exact congrArg (fun p : WithLp 2 (W × ℝ) => p.fst) h
  let e := LinearEquiv.ofInjective (linearHeightGraph ℓ).toLinearMap hinj
  have hc : Continuous e := e.toContinuousLinearEquiv.continuous
  have he : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  obtain ⟨T, hT, hbound⟩ :=
    ((isCompact_closedBall (0 : W) R).image hc).isBounded.exists_pos_norm_lt
  refine (he.integrableOn_map_iff.mp
    (integrableOn_ball_invSqrtNormSub (μ.map e) s hT)).mono_set ?_
  intro w hw
  exact mem_ball_zero_iff.mpr (hbound _ ⟨w, hw, rfl⟩)

/-- Inverse norm of the difference from a pole with real part `s` and imaginary
part `ℓ w`, on the horizontal edge with sign `ε`. -/
def ballEdgePoleKernel (ℓ : W →L[ℝ] ℝ) (s R ε : ℝ) (q : W × ℝ) : ℝ :=
  ‖((q.2 - s : ℝ) : ℂ) + ((ε * √(R ^ 2 - ‖q.1‖ ^ 2) - ℓ q.1 : ℝ) : ℂ) * I‖⁻¹

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem ballEdgePoleKernel_le (ℓ : W →L[ℝ] ℝ) (s : ℝ) {R ε : ℝ}
    (hR : 0 < R) (hε : ε ^ 2 = 1) (q : W × ℝ) (hw : ‖q.1‖ ≤ R)
    (hρ : ‖linearHeightGraph ℓ q.1‖ ≠ R) (hr : q.2 ≠ s) :
    ballEdgePoleKernel ℓ s R ε q ≤
      √(1 + ‖ℓ‖) * invSqrtAbsSub R ‖linearHeightGraph ℓ q.1‖ * invSqrtAbsSub s q.2 := by
  let H := ε * √(R ^ 2 - ‖q.1‖ ^ 2)
  let ρ := ‖linearHeightGraph ℓ q.1‖
  let C := 1 + ‖ℓ‖
  let z := ((q.2 - s : ℝ) : ℂ) + ((H - ℓ q.1 : ℝ) : ℂ) * I
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrad := sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR.le).mpr hw)
  have hHsq : H ^ 2 = R ^ 2 - ‖q.1‖ ^ 2 := by
    simp only [H, mul_pow, hε, one_mul, Real.sq_sqrt hrad]
  have hH : |H| ≤ R := by
    rw [← sq_le_sq₀ (abs_nonneg _) hR.le, sq_abs, hHsq]
    linarith [sq_nonneg ‖q.1‖]
  have hℓ : |ℓ q.1| ≤ ‖ℓ‖ * R :=
    (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm q.1 :
      |ℓ q.1| ≤ ‖ℓ‖ * ‖q.1‖).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hsum : |H + ℓ q.1| ≤ R * C := by
    refine (abs_add_le _ _).trans ((add_le_add hH hℓ).trans_eq ?_)
    dsimp [C]
    ring
  have hfactor : |H - ℓ q.1| * |H + ℓ q.1| = |ρ - R| * (R + ρ) := by
    have hρsq : ρ ^ 2 = ‖q.1‖ ^ 2 + (ℓ q.1) ^ 2 := norm_sq_linearHeightGraph ℓ q.1
    rw [← abs_mul, show (H - ℓ q.1) * (H + ℓ q.1) = (ρ - R) * (-(R + ρ)) by
      nlinarith [hHsq, hρsq], abs_mul, abs_neg, abs_of_nonneg (add_nonneg hR.le (norm_nonneg _))]
  have hdiff : |ρ - R| ≤ C * |H - ℓ q.1| := by
    apply le_of_mul_le_mul_right _ hR
    calc
      _ ≤ |ρ - R| * (R + ρ) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)
      _ = |H - ℓ q.1| * |H + ℓ q.1| := hfactor.symm
      _ ≤ |H - ℓ q.1| * (R * C) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = _ := by ring
  have hre : |q.2 - s| ≤ ‖z‖ := by simpa [z, Complex.add_re, Complex.mul_re] using abs_re_le_norm z
  have him : |H - ℓ q.1| ≤ ‖z‖ := by
    simpa [z, Complex.add_im, Complex.mul_im] using abs_im_le_norm z
  have hprod : |ρ - R| * |q.2 - s| ≤ C * ‖z‖ ^ 2 := by
    calc
      _ ≤ (C * ‖z‖) * ‖z‖ :=
        mul_le_mul (hdiff.trans (mul_le_mul_of_nonneg_left him hC)) hre (abs_nonneg _)
          (mul_nonneg hC (norm_nonneg _))
      _ = _ := by ring
  have hroot := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)] at hroot
  have hn := (abs_pos.mpr (sub_ne_zero.mpr hr)).trans_le hre
  have hrootPos : 0 < √|ρ - R| * √|q.2 - s| :=
    mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hρ)))
      (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hr)))
  change ‖z‖⁻¹ ≤ _
  calc
    ‖z‖⁻¹ = 1 / ‖z‖ := (one_div _).symm
    _ ≤ √C / (√|ρ - R| * √|q.2 - s|) :=
      (div_le_div_iff₀ hn hrootPos).mpr (by simpa only [one_mul] using hroot)
    _ = _ := by
      simp only [C, ρ, invSqrtAbsSub, div_eq_mul_inv, mul_inv_rev]
      ring

/-- A simple pole with a fixed real part and a linear imaginary height is integrable
on the product of the closed transverse ball and the real interval. -/
theorem integrable_ballEdgePoleKernel (μ : Measure W) [IsAddHaarMeasure μ]
    (ℓ : W →L[ℝ] ℝ) (s : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : ε ^ 2 = 1)
    {a b : ℝ} (hab : a ≤ b) :
    Integrable (ballEdgePoleKernel ℓ s R ε)
      ((μ.restrict (closedBall 0 R)).prod (volume.restrict (Ioc a b))) := by
  have h₁ := (integrableOn_closedBall_invSqrtGraphNormSub μ ℓ R R).const_mul √(1 + ‖ℓ‖)
  have h₂ := (integrableOn_Icc_invSqrtAbsSub s hab).mono_set Ioc_subset_Icc_self
  refine (h₁.mul_prod h₂).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold ballEdgePoleKernel
    fun_prop
  rw [Measure.prod_restrict]
  have hgraph : ∀ᵐ w ∂μ, ‖linearHeightGraph ℓ w‖ ≠ R := by
    simpa only [ae_iff, not_not, Set.preimage, mem_sphere, dist_zero_right] using
      measure_preimage_sphere_linearHeightGraph μ ℓ hR
  have hreal : ∀ᵐ r : ℝ ∂volume, r ≠ s := by simp [ae_iff]
  have hsing : ∀ᵐ q ∂(μ.prod volume), ‖linearHeightGraph ℓ q.1‖ ≠ R ∧ q.2 ≠ s := by
    apply (ae_prod_iff_ae_ae (by measurability)).mpr
    exact hgraph.mono fun _ hw => hreal.mono fun _ hr => ⟨hw, hr⟩
  filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_Ioc),
    ae_restrict_of_ae hsing] with q hq hq'
  have hnonneg : 0 ≤ ballEdgePoleKernel ℓ s R ε q := inv_nonneg.mpr (norm_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  exact ballEdgePoleKernel_le ℓ s hR hε q (mem_closedBall_zero_iff.mp hq.1) hq'.1 hq'.2

end Langlands.Analysis
