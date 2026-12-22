import Langlands.Analysis.SmoothIntervalParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth symmetric differences at a square root -/

noncomputable section

open Filter Asymptotics
open scoped ContDiff Topology

namespace Langlands.Endoscopy.EllipticSL2

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Divided difference from zero in the last coordinate, with its derivative at zero. -/
def radialSlope (H : E × ℝ → V) (p : E × ℝ) : V :=
  ∫ u : ℝ in (0 : ℝ)..1, fderiv ℝ H (p.1, u * p.2) (0, 1)

variable {H : E × ℝ → V} (hH : ContDiff ℝ ∞ H)

omit [CompleteSpace V] in
include hH in
theorem radialSlope_smooth : ContDiff ℝ ∞ (radialSlope H) := by
  apply Langlands.Analysis.contDiff_intervalIntegral_of_joint
    (h := fun p : (E × ℝ) × ℝ => fderiv ℝ H (p.1.1, p.2 * p.1.2) (0, 1)) _ zero_le_one
  have hg : ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ =>
      ((p.1.1, p.2 * p.1.2), ((0,1) : E × ℝ))) := by fun_prop
  exact (hH.contDiff_fderiv_apply (m := ∞) (by simp)).comp hg

include hH in
theorem smul_radialSlope (x : E) (r : ℝ) :
    r • radialSlope H (x,r) = H (x,r) - H (x,0) := by
  let G := fun u : ℝ => fderiv ℝ H (x, u * r) (0, 1)
  have hg : Continuous (fun u : ℝ => ((x,u*r), ((0,1) : E × ℝ))) := by fun_prop
  have hG : Continuous G :=
    (hH.contDiff_fderiv_apply (m := ∞) (by simp)).continuous.comp hg
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => H (x,v*r)) (r • G u) u := by
    have hp : HasDerivAt (fun v : ℝ => (x,v*r)) (0,r) u := by
      simpa using HasDerivAt.prodMk (hasDerivAt_const u x) ((hasDerivAt_id' u).mul_const r)
    have h := (hH.differentiable (by simp) (x,u*r)).hasFDerivAt.comp_hasDerivAt u hp
    rw [show ((0,r) : E × ℝ) = r • (0,1) by simp, map_smul] at h
    exact h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun u _ => hd u) ((continuous_const.smul hG).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul, one_mul, zero_mul] at he
  exact he

omit [CompleteSpace V] in
private theorem vanishing_smul {q : E → ℝ} {f : E → V} {x : E}
    (hq : HasFDerivAt q (0 : E →L[ℝ] ℝ) x) (hx : q x = 0) (hf : ContinuousAt f x) :
    HasFDerivAt (fun y => q y • f y) (0 : E →L[ℝ] V) x := by
  rw [hasFDerivAt_iff_isLittleO] at hq ⊢
  simp only [hx, zero_smul, zero_apply, sub_zero] at hq ⊢
  rw [← isLittleO_norm_right] at hq ⊢
  simpa using hq.smul_isBigO (hf.tendsto.isBigO_one ℝ)

/-- Add the values on the two sheets of `r² = q x`. -/
def sheetSum (q : E → ℝ) (H : E × ℝ → V) (x : E) : V :=
  H (x, √(q x)) + H (x, -√(q x))

variable {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (hn : ∀ x, 0 ≤ q x)

omit [CompleteSpace V] in
include hH hq in
theorem sheetSum_continuous : Continuous (sheetSum q H) := by
  unfold sheetSum
  have := hH.continuous
  have := hq.continuous
  fun_prop

include hH hn in
theorem sheetSum_decompose (x : E) : sheetSum q H x =
    (H (x,0) + H (x,0)) + q x • sheetSum q (radialSlope (radialSlope H)) x := by
  have h (t : ℝ) (ht : t ^ 2 = q x) :
      q x • radialSlope (radialSlope H) (x,t) =
        H (x,t) - H (x,0) - t • radialSlope H (x,0) := by
    rw [← ht, sq, mul_smul, smul_radialSlope (radialSlope_smooth hH), smul_sub,
      smul_radialSlope hH]
  rw [sheetSum, sheetSum, smul_add, h _ (Real.sq_sqrt (hn x)),
    h _ ((neg_sq _).trans (Real.sq_sqrt (hn x))), neg_smul]
  abel

omit [CompleteSpace V] in
include hH in
private theorem smooth_partial (v : E × ℝ) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ H p v) :=
  (hH.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk (contDiff_const (c := v)))

private def sheetDerivative (q : E → ℝ) (H : E × ℝ → V) (v : E) (p : E × ℝ) : V :=
  fderiv ℝ H p (v,0) + (fderiv ℝ q p.1 v / 2) •
    radialSlope (fun z => fderiv ℝ H z (0,1)) p

omit [CompleteSpace V] in
include hH hq in
private theorem smooth_sheetDerivative (v : E) : ContDiff ℝ ∞ (sheetDerivative q H v) := by
  have hg : ContDiff ℝ ∞ (fun p : E × ℝ => fderiv ℝ q p.1 v) :=
    (hq.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_fst.prodMk (contDiff_const (c := v)))
  exact (smooth_partial hH (v,0)).add
    ((hg.div_const 2).smul (radialSlope_smooth (smooth_partial hH (0,1))))

include hH in
private theorem split_partial (x v : E) (r a : ℝ) (hr : r ≠ 0) :
    fderiv ℝ H (x,r) (v, (1 / (2 * r)) * a) =
      fderiv ℝ H (x,r) (v,0) + (a / 2) • radialSlope (fun p => fderiv ℝ H p (0,1)) (x,r) +
        ((1 / (2 * r)) * a) • fderiv ℝ H (x,0) (0,1) := by
  let c := (1 / (2 * r)) * a
  have hc : a / 2 = c * r := by dsimp [c]; field_simp
  rw [hc, mul_smul, smul_radialSlope (smooth_partial hH (0,1)),
    show (v, (1 / (2 * r)) * a) = ((v,0) : E × ℝ) + c • (0,1) by simp [c],
    map_add, map_smul, smul_sub]
  dsimp only [c]
  abel

include hH hq hn in
private theorem sheetSum_diff (x : E) :
    DifferentiableAt ℝ (sheetSum q H) x ∧
      ∀ v, fderiv ℝ (sheetSum q H) x v = sheetSum q (sheetDerivative q H v) x := by
  have hD := hH.differentiable (by simp)
  by_cases hx : q x = 0
  · have hmin : IsLocalMin q x := Eventually.of_forall fun y => hx ▸ hn y
    have hzero := hmin.fderiv_eq_zero
    have hq' := (hq.differentiable (by simp) x).hasFDerivAt
    rw [hzero] at hq'
    have hf := vanishing_smul hq' hx
      (sheetSum_continuous (radialSlope_smooth (radialSlope_smooth hH)) hq).continuousAt
    have hg := (hD (x,0)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (0 : ℝ) x))
    have h := (hg.add hg).add hf
    have he : sheetSum q H = _ := funext (sheetSum_decompose hH hn)
    rw [he]
    refine ⟨h.differentiableAt, fun v => ?_⟩
    rw [show fderiv ℝ (fun y => H (y,0) + H (y,0) +
      q y • sheetSum q (radialSlope (radialSlope H)) y) x = _ from h.fderiv]
    simp [sheetSum, sheetDerivative, hx, hzero]
  · have hr := ((hq.differentiable (by simp) x).hasFDerivAt.sqrt hx)
    have hp := (hD (x,√(q x))).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hr)
    have hm := (hD (x,-√(q x))).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hr.neg)
    have h := hp.add hm
    refine ⟨h.differentiableAt, fun v => ?_⟩
    rw [show fderiv ℝ (sheetSum q H) x = _ from h.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      smul_apply, neg_apply, smul_eq_mul]
    have hp' := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hn x) (Ne.symm hx))).ne'
    rw [show -((1 / (2 * √(q x))) * fderiv ℝ q x v) =
        (1 / (2 * -√(q x))) * fderiv ℝ q x v by ring,
      split_partial hH _ _ _ _ hp', split_partial hH _ _ _ _ (neg_ne_zero.mpr hp')]
    simp only [sheetSum, sheetDerivative, mul_neg, div_neg, neg_mul, neg_smul]
    abel

variable [FiniteDimensional ℝ E]

include hH hq hn in
theorem sheetSum_smooth : ContDiff ℝ ∞ (sheetSum q H) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing H with
  | zero => simpa using sheetSum_continuous hH hq
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (sheetSum_diff hH hq hn x).1, by simp, fun v => ?_⟩
    simp_rw [fun x => (sheetSum_diff hH hq hn x).2 v]
    exact ih (smooth_sheetDerivative hH hq v)

/-- Smooth extension of the difference between the two sheets divided by the radius. -/
def symmetricSlope (q : E → ℝ) (H : E × ℝ → V) : E → V := sheetSum q (radialSlope H)

include hH hq hn in
theorem symmetricSlope_smooth : ContDiff ℝ ∞ (symmetricSlope q H) :=
  sheetSum_smooth (radialSlope_smooth hH) hq hn

omit [FiniteDimensional ℝ E] in
include hH in
theorem smul_symmetricSlope (q : E → ℝ) (x : E) :
    √(q x) • symmetricSlope q H x = H (x,√(q x)) - H (x,-√(q x)) := by
  have h := smul_radialSlope hH x (-√(q x))
  rw [neg_smul, neg_eq_iff_eq_neg] at h
  rw [symmetricSlope, sheetSum, smul_add, smul_radialSlope hH, h]
  abel

omit [FiniteDimensional ℝ E] in
theorem symmetricSlope_at_zero {x : E} (hx : q x = 0) :
    symmetricSlope q H x = (2 : ℝ) • fderiv ℝ H (x,0) (0,1) := by
  simp [symmetricSlope, sheetSum, radialSlope, hx, intervalIntegral.integral_const, two_smul]

omit [FiniteDimensional ℝ E] in
include hH in
theorem symmetricSlope_eq_zero {x : E} (h : ∀ t : ℝ, H (x,t) = 0) (q : E → ℝ) :
    symmetricSlope q H x = 0 := by
  by_cases hr : √(q x) = 0
  · have hp : HasDerivAt (fun t : ℝ => (x,t)) (0,1) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const _ x) (hasDerivAt_id' _)
    have hd := (hH.differentiable (by simp) (x,0)).hasFDerivAt.comp_hasDerivAt 0 hp
    have hz : fderiv ℝ H (x,0) (0,1) = 0 := by
      simp only [Function.comp_def, h] at hd
      exact hd.unique (hasDerivAt_const _ _)
    simp [symmetricSlope, sheetSum, radialSlope, hr, hz]
  · exact (smul_eq_zero.mp (by rw [smul_symmetricSlope hH, h, h, sub_self] :
      √(q x) • symmetricSlope q H x = 0)).resolve_left hr

end Langlands.Endoscopy.EllipticSL2
