import Langlands.Analysis.SmoothIntervalIntegralOn
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # The Poincaré homotopy on an open convex set -/

noncomputable section

open MeasureTheory Set ContinuousAlternatingMap
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private abbrev Alt (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (q : ℕ) :=
  B [⋀^Fin q]→L[ℝ] F

private def horizontal {q : ℕ} (a : Alt (F := F) (E × ℝ) q) : Alt (F := F) E q :=
  a.compContinuousLinearMap (ContinuousLinearMap.inl ℝ E ℝ)

private def contractVertical (q : ℕ) :
    Alt (F := F) (E × ℝ) (q + 1) →L[ℝ] Alt (F := F) E q :=
  (compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)).comp
    ((ContinuousLinearMap.apply ℝ _ ((0, 1) : E × ℝ)).comp curryLeftLI.toContinuousLinearMap)

omit [CompleteSpace F] in
private theorem contractVertical_apply {q : ℕ} (a : Alt (F := F) (E × ℝ) (q + 1))
    (v : Fin q → E) :
    contractVertical q a v = a (Fin.cons (0, 1) (fun i => (v i, 0))) := rfl

private def evalAlt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {q : ℕ}
    (v : Fin q → B) : Alt (F := F) B q →L[ℝ] F :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => B) F v).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

omit [CompleteSpace F] in
private theorem fderiv_slice_apply {h : E × ℝ → F} {x : E} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x, t)) (v : E) :
    fderiv ℝ (fun y => h (y, t)) x v = fderiv ℝ h (x, t) (v, 0) := by
  have hd := hh.hasFDerivAt.comp (f := fun y : E => (y, t)) x (hasFDerivAt_prodMk_left x t)
  rw [show (fun y => h (y, t)) = h ∘ (fun y : E => (y, t)) from rfl, hd.fderiv]
  rfl

omit [CompleteSpace F] in
private theorem deriv_vertical_apply {h : E × ℝ → F} {x : E} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x, t)) :
    deriv (fun u => h (x, u)) t = fderiv ℝ h (x, t) (0, 1) := by
  have hd := hh.hasFDerivAt.comp (f := fun u : ℝ => (x, u)) t (hasFDerivAt_prodMk_right x t)
  rw [← fderiv_apply_one_eq_deriv, show (fun u => h (x, u)) = h ∘ (fun u : ℝ => (x, u)) from rfl,
    hd.fderiv]
  rfl

omit [CompleteSpace F] in
/-- The vertical derivative of the horizontal restriction of a closed form on a cylinder is
its horizontal exterior derivative after contraction by the vertical vector. -/
private theorem cylinder_closed {q : ℕ} {φ : E × ℝ → Alt (F := F) (E × ℝ) (q + 1)}
    {x : E} {t : ℝ} (hd : DifferentiableAt ℝ φ (x, t)) (hz : extDeriv φ (x, t) = 0)
    (v : Fin (q + 1) → E) :
    extDeriv (fun y => contractVertical q (φ (y, t))) x v =
      deriv (fun u => horizontal (φ (x, u)) v) t := by
  let w : Fin (q + 1) → E × ℝ := fun i => (v i, 0)
  have he (u : Fin (q + 1) → E × ℝ) :
      DifferentiableAt ℝ (fun p => φ p u) (x, t) :=
    (evalAlt (F := F) u).differentiableAt.comp (x, t) hd
  have hslice : DifferentiableAt ℝ (fun y => contractVertical q (φ (y, t))) x :=
    (contractVertical (E := E) (F := F) q).differentiableAt.comp (f := fun y => φ (y, t)) x
      (hd.comp (f := fun y : E => (y, t)) x (hasFDerivAt_prodMk_left x t).differentiableAt)
  have ha := congrArg (fun a : Alt (F := F) (E × ℝ) (q + 2) => a (Fin.cons (0, 1) w)) hz
  rw [extDeriv_apply hd, Fin.sum_univ_succ] at ha
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero,
    pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at ha
  have hA : fderiv ℝ (fun p => φ p w) (x, t) (0, 1) = ∑ j : Fin (q + 1), (-1 : ℤ) ^ (j : ℕ) •
      fderiv ℝ (fun p => φ p (j.succ.removeNth
        (Fin.cons ((0, 1) : E × ℝ) w : Fin (q + 2) → E × ℝ))) (x, t) (w j) := by
    rw [← sub_eq_zero, sub_eq_add_neg]
    exact ha
  rw [extDeriv_apply hslice, show (fun u => horizontal (φ (x, u)) v) =
    (fun u => φ (x, u) w) from rfl, deriv_vertical_apply (he w), hA]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : j.succ.removeNth (Fin.cons ((0, 1) : E × ℝ) w : Fin (q + 2) → E × ℝ) =
      (Fin.cons ((0, 1) : E × ℝ) (j.removeNth w) : Fin (q + 1) → E × ℝ) :=
    Fin.cons_comp_succ_succAbove _ _ _
  rw [hr]
  congr 1
  exact fderiv_slice_apply (he (Fin.cons (0, 1) (j.removeNth w))) (v j)

private def radial (p : E × ℝ) : E := p.2 • p.1

private theorem contDiff_radial : ContDiff ℝ ∞ (radial : E × ℝ → E) :=
  contDiff_snd.smul contDiff_fst

private theorem radial_mem {s : Set E} (hc : Convex ℝ s) (h0 : (0 : E) ∈ s)
    {x : E} (hx : x ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : radial (x, t) ∈ s := by
  simpa only [radial, smul_zero, zero_add] using
    hc h0 hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private def radialPullback {q : ℕ} (φ : E → Alt (F := F) E q) (p : E × ℝ) :
    Alt (F := F) (E × ℝ) q := (φ (radial p)).compContinuousLinearMap (fderiv ℝ radial p)

omit [CompleteSpace F] in
private theorem contDiffOn_radialPullback {q : ℕ} {φ : E → Alt (F := F) E q} {s : Set E}
    (hφ : ContDiffOn ℝ ∞ φ s) : ContDiffOn ℝ ∞ (radialPullback φ) (radial ⁻¹' s) := by
  have hc : ContDiff ℝ ∞ (fun l : E × ℝ →L[ℝ] E =>
      (compContinuousLinearMapCLM l : Alt (F := F) E q →L[ℝ] Alt (F := F) (E × ℝ) q)) :=
    contDiffOn_univ.mp (cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  have hd := (contDiff_succ_iff_fderiv.mp
    (show ContDiff ℝ (∞ + 1) (radial : E × ℝ → E) from by simpa using contDiff_radial)).2.2
  exact (hc.comp hd).contDiffOn.clm_apply
    (hφ.comp contDiff_radial.contDiffOn fun _ hp => hp)

omit [CompleteSpace F] in
private theorem radialPullback_closed {q : ℕ} {φ : E → Alt (F := F) E q} {s : Set E}
    (hs : IsOpen s) (hφ : ContDiffOn ℝ ∞ φ s) (hclosed : EqOn (extDeriv φ) 0 s)
    {p : E × ℝ} (hp : radial p ∈ s) : extDeriv (radialPullback φ) p = 0 := by
  have he := extDeriv_pullback
    ((hφ.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp))
    (contDiff_radial.contDiffAt (x := p)) (by simp)
  change extDeriv (radialPullback φ) p = _ at he
  rw [hclosed hp, Pi.zero_apply] at he
  rw [he]
  ext v
  simp

private theorem fderiv_radial_horizontal (x v : E) (t : ℝ) :
    fderiv ℝ (radial : E × ℝ → E) (x, t) (v, 0) = t • v := by
  have hd : HasFDerivAt (fun y : E => radial (y, t))
      (t • ContinuousLinearMap.id ℝ E) x := (t • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hc := (contDiff_radial.differentiable (by simp) (x, t)).hasFDerivAt.comp
    (f := fun y : E => (y, t)) x (hasFDerivAt_prodMk_left x t)
  have he := DFunLike.congr_fun (hc.unique hd) v
  simpa using he

/-- A smooth closed form of positive degree on a convex open set containing `0` has a smooth
primitive. Its primitive is the integrated contraction of the pullback along `(x,t) ↦ t • x`. -/
theorem exists_primitive_of_convex {q : ℕ} {s : Set E} (hs : IsOpen s) (hc : Convex ℝ s)
    (h0 : (0 : E) ∈ s) {φ : E → Alt (F := F) E (q + 1)} (hφ : ContDiffOn ℝ ∞ φ s)
    (hclosed : EqOn (extDeriv φ) 0 s) :
    ∃ η : E → Alt (F := F) E q, ContDiffOn ℝ ∞ η s ∧ EqOn (extDeriv η) φ s := by
  let Ω := radialPullback φ
  let C := contractVertical q ∘ Ω
  let η (x : E) := ∫ t in (0 : ℝ)..1, C (x, t)
  have hU : IsOpen ((radial : E × ℝ → E) ⁻¹' s) := hs.preimage contDiff_radial.continuous
  have hΩ := contDiffOn_radialPullback hφ
  have hC : ContDiffOn ℝ ∞ C (radial ⁻¹' s) := (contractVertical q).contDiff.comp_contDiffOn hΩ
  have hu : s ×ˢ Icc (0 : ℝ) 1 ⊆ radial ⁻¹' s := fun p hp => radial_mem hc h0 hp.1 hp.2
  have hI := contDiffOn_intervalIntegral_open_domain hs zero_le_one hU hu hC
  refine ⟨η, hI.1, fun x hx => ?_⟩
  ext v
  have hsmooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ Ω (x, t) :=
    hΩ.contDiffAt (hU.mem_nhds (hu ⟨hx, ht⟩))
  have hclosedΩ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : extDeriv Ω (x, t) = 0 :=
    radialPullback_closed hs hφ hclosed (hu ⟨hx, ht⟩)
  have hf (j : Fin (q + 1)) :
      fderiv ℝ (fun y => η y (j.removeNth v)) x (v j) =
        ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => C (y, t) (j.removeNth v)) x (v j) := by
    let L := evalAlt (F := F) (j.removeNth v)
    have hDeriv := contDiffOn_intervalIntegral_open_domain hs zero_le_one hU hu
      (L.contDiff.comp_contDiffOn hC)
    have he (y : E) (hy : y ∈ s) :
        (∫ t in (0 : ℝ)..1, L (C (y, t))) = L (η y) := by
      have hcont : ContinuousOn (fun t => C (y, t)) (Icc (0 : ℝ) 1) :=
        hC.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => hu ⟨hy, ht⟩)
      exact L.intervalIntegral_comp_comm (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    have hE : (fun y => ∫ t in (0 : ℝ)..1, L (C (y, t))) =ᶠ[nhds x]
        (fun y => η y (j.removeNth v)) := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact he y hy
    rw [← hE.fderiv_eq]
    exact hDeriv.2 x hx (v j)
  have htDiff (j : Fin (q + 1)) : ContinuousOn
      (fun t => (-1 : ℤ) ^ j.val • fderiv ℝ (fun y => C (y, t) (j.removeNth v)) x (v j))
        (Icc (0 : ℝ) 1) := by
    let L := evalAlt (F := F) (j.removeNth v)
    have hh := (L.contDiff.comp_contDiffOn hC).fderiv_of_isOpen hU (m := 1) (by simp)
    have hs' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        fderiv ℝ (fun y => C (y, t) (j.removeNth v)) x (v j) =
          fderiv ℝ (L ∘ C) (x, t) (v j, 0) :=
      fderiv_slice_apply ((((L.contDiff.comp_contDiffOn hC).contDiffAt
        (hU.mem_nhds (hu ⟨hx, ht⟩))).differentiableAt (by simp))) _
    have hcont := (hh.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hu ⟨hx, ht⟩)).clm_apply (continuousOn_const (c := ((v j, 0) : E × ℝ)))
    refine (hcont.const_smul ((-1 : ℤ) ^ j.val)).congr ?_
    intro t ht
    exact congrArg ((-1 : ℤ) ^ j.val • ·) (hs' t ht)
  rw [extDeriv_apply ((hI.1.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp))]
  have hFTC : ∫ t in (0 : ℝ)..1, deriv (fun u => horizontal (Ω (x, u)) v) t =
      horizontal (Ω (x, 1)) v - horizontal (Ω (x, 0)) v := by
    apply intervalIntegral.integral_deriv_of_contDiffOn_Icc _ zero_le_one
    let L := evalAlt (F := F) (fun i => ((v i, 0) : E × ℝ))
    exact (L.contDiff.comp_contDiffOn hΩ).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht => hu ⟨hx, ht⟩) |>.of_le (by simp)
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ j : Fin (q + 1), (-1 : ℤ) ^ j.val •
          fderiv ℝ (fun y => C (y, t) (j.removeNth v)) x (v j) := by
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        (htDiff j).intervalIntegrable_of_Icc zero_le_one)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf j, ← Int.cast_smul_eq_zsmul ℝ, ← intervalIntegral.integral_smul]
      simp only [Int.cast_smul_eq_zsmul]
    _ = ∫ t in (0 : ℝ)..1, deriv (fun u => horizontal (Ω (x, u)) v) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hDt := (hsmooth t ht).differentiableAt (by simp)
      have hsl : DifferentiableAt ℝ (fun y => contractVertical q (Ω (y, t))) x :=
        (contractVertical (E := E) (F := F) q).differentiableAt.comp (f := fun y => Ω (y, t)) x
          (hDt.comp (f := fun y : E => (y, t)) x (hasFDerivAt_prodMk_left x t).differentiableAt)
      rw [← cylinder_closed hDt (hclosedΩ t ht) v, extDeriv_apply hsl]
      all_goals rfl
    _ = φ x v := by
      rw [hFTC]
      change φ (radial (x, 1)) (fun i => fderiv ℝ radial (x, 1) (v i, 0)) -
          φ (radial (x, 0)) (fun i => fderiv ℝ radial (x, 0) (v i, 0)) = φ x v
      simp only [fderiv_radial_horizontal, one_smul, zero_smul]
      rw [(φ (radial (x, 0))).map_coord_zero (m := fun _ => 0) (0 : Fin (q + 1)) rfl, sub_zero,
        show radial (x, (1 : ℝ)) = x from one_smul ℝ x]

end Langlands.Analysis
