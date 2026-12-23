import Langlands.Covering.KazhdanPatterson.KPTraceSpinHalfAngle
import Langlands.Covering.KazhdanPatterson.KPTraceProfileAbel

/-! # Recovery of the principal spin test from normalized triangular integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open Real Filter _root_.MeasureTheory Set
open scoped Matrix.Norms.Operator
local notation "GL" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ

/-- Express the spherical part of the spin test in the radial variable
of the linear test, including the factor removed in `halfWeight`. -/
def spinProfile (g : GL → ℂ) (c t : ℝ) : ℂ :=
  √(2 * (t + 2)) • profile g (2*c) ((t+2)^2 - 4)

private theorem continuous_profile {f : GL → ℂ} (hf : Continuous f) (s : ℝ) :
    Continuous (profile f s) := by
  have he : Continuous (fun t : ℝ => (s, shear (√t : ℝ))) :=
    continuous_const.prodMk (continuous_shear.comp continuous_id.sqrt)
  exact hf.comp (continuous_dilate.comp he)

private theorem profile_eventually_zero {f : GL → ℂ} (hf : HasCompactSupport f) (s : ℝ) :
    ∀ᶠ t in atTop, profile f s t = 0 := by
  have hc : Continuous (fun x : GL => (exp s)⁻¹ * x.val 0 1) := by fun_prop
  obtain ⟨b,hb⟩ := (hf.isCompact.image hc).bddAbove
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop b)] with t ht
  by_contra hn
  apply (not_le.mpr ht)
  apply hb
  refine ⟨dilate s (shear (√t : ℝ)), subset_tsupport _ hn, ?_⟩
  change (exp s)⁻¹ * (exp s • (shear (√t : ℝ)).val) 0 1 = _
  rw [Matrix.smul_apply, smul_eq_mul, shear_entry, inv_mul_cancel_left₀ (exp_pos s).ne']

theorem continuous_spinProfile {g : GL → ℂ} (hg : Continuous g) (c : ℝ) :
    Continuous (spinProfile g c) := by
  unfold spinProfile
  have hs : Continuous (fun t : ℝ => √(2 * (t + 2))) := by fun_prop
  have ht : Continuous (fun t : ℝ => (t + 2)^2 - 4) := by fun_prop
  exact hs.smul ((continuous_profile hg (2*c)).comp ht)

theorem spinProfile_eventually_zero {g : GL → ℂ} (hg : HasCompactSupport g) (c : ℝ) :
    ∀ᶠ t in atTop, spinProfile g c t = 0 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (profile_eventually_zero hg (2*c))
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with t ht hp
  rw [spinProfile, ha _ (by nlinarith), smul_zero]

theorem spinHalfAngle_smul_eq_halfProfile {g : GL → ℂ}
    (hg : ∀ (k l : U) y, g (Unitary.toUnits k * y * Unitary.toUnits l) = g y)
    {x : GL} (hd : 0 < x.val.det) (ht : -2 < realTrace x) :
    spinHalfAngle x • g x = halfProfile (spinProfile g (2⁻¹ * log (radius x)))
      (realTrace x) (realSkew x) := by
  have hl := lengthParam_pos x
  have hp : 0 < lengthParam x + realTrace x := (mem_polarDomain_of_trace hd ht).2
  have hw : spinHalfAngle x = √(lengthParam x + realTrace x) / (2 * lengthParam x) *
      √(2 * lengthParam x) := by
    have ha := Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hl)
    rw [spinHalfAngle, Real.sqrt_div hp.le]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [halfProfile, halfWeight, ← lengthParam_polar rfl _ (det_project_pos hd),
    spinProfile, sub_add_cancel, mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0),
    lengthParam_sq, add_sub_cancel_right, smul_smul, ← hw, ← eq_profile hg x]

private theorem exists_triangle_params (c t : ℝ) (ht : 2 ≤ t) :
    ∃ a b : ℝˣ, 0 < (a : ℝ) ∧ 0 < (b : ℝ) ∧
      log (√(‖(a : ℝ)‖ * ‖(b : ℝ)‖)) = c ∧ gap (log (‖(a : ℝ)‖ / ‖(b : ℝ)‖)) + 2 = t := by
  let d := gapInv (t - 2) / 2
  let a : ℝˣ := Units.mk0 (exp (c+d)) (exp_pos _).ne'
  let b : ℝˣ := Units.mk0 (exp (c-d)) (exp_pos _).ne'
  have ha : 0 < (a : ℝ) := exp_pos _
  have hb : 0 < (b : ℝ) := exp_pos _
  refine ⟨a,b,ha,hb,?_⟩
  simp only [Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  rw [log_sqrt (mul_pos ha hb).le, log_mul ha.ne' hb.ne', log_div ha.ne' hb.ne',
    show log (a : ℝ) = c+d from log_exp _, show log (b : ℝ) = c-d from log_exp _,
    show c+d-(c-d) = gapInv (t-2) by unfold d; ring, gap_gapInv (by linarith)]
  constructor <;> ring

variable {f g : GL → ℂ}

theorem spinProfile_eq_of_triangle (hf : Continuous f) (hk : HasCompactSupport f)
    (hg : Continuous g) (hl : HasCompactSupport g)
    (hf' : ∀ (k l : U) y, f (Unitary.toUnits k * y * Unitary.toUnits l) = f y)
    (hg' : ∀ (k l : U) y, g (Unitary.toUnits k * y * Unitary.toUnits l) = g y)
    (h : ∀ a b : ℝˣ, 0 < (a : ℝ) → 0 < (b : ℝ) →
      (∫ w, spinHalfAngle (triangle (a^2) (b^2) w) • g (triangle (a^2) (b^2) w)) =
      ∫ u, f (triangle a b u)) (c : ℝ) : EqOn (spinProfile g c) (profile f c) (Ici 0) := by
  apply eqOn_of_halfProfile_split (continuous_profile hf c) (continuous_spinProfile hg c)
    (profile_eventually_zero hk c) (spinProfile_eventually_zero hl c)
  intro t ht
  obtain ⟨a,b,ha,hb,hc,he⟩ := exists_triangle_params c t ht
  refine Eq.trans ?_ ((h a b ha hb).trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    have htr : realTrace (triangle (a^2) (b^2) w) = t :=
      (realTrace_triangle_sq rfl a b w).trans he
    rw [spinHalfAngle_smul_eq_halfProfile hg' (pos_of_det_project (det_project_triangle_sq rfl _ _ _))
      (by rw [htr]; linarith), htr, realSkew_triangle, radius_triangle_sq,
      ← hc, log_sqrt (by positivity), div_eq_inv_mul _ (2 : ℝ)]
    rfl
  · apply integral_congr_ae
    filter_upwards with u
    rw [eq_profile hf' (triangle a b u), radius_triangle, hc, excess_triangle,
      Real.norm_eq_abs u, sq_abs]
    congr 1
    linarith

theorem spinHalfAngle_eq_halfTransfer_of_triangle (hf : Continuous f) (hk : HasCompactSupport f)
    (hg : Continuous g) (hl : HasCompactSupport g)
    (hf' : ∀ (k l : U) y, f (Unitary.toUnits k * y * Unitary.toUnits l) = f y)
    (hg' : ∀ (k l : U) y, g (Unitary.toUnits k * y * Unitary.toUnits l) = g y)
    (h : ∀ a b : ℝˣ, 0 < (a : ℝ) → 0 < (b : ℝ) →
      (∫ w, spinHalfAngle (triangle (a^2) (b^2) w) • g (triangle (a^2) (b^2) w)) =
      ∫ u, f (triangle a b u)) {x : GL} (hd : 0 < x.val.det) (ht : -2 < realTrace x) :
    spinHalfAngle x • g x = halfTransfer f x := by
  rw [spinHalfAngle_smul_eq_halfProfile hg' hd ht, halfTransfer_polar rfl _ _ (det_project_pos hd)]
  unfold halfProfile
  congr 1
  refine spinProfile_eq_of_triangle hf hk hg hl hf' hg' h _ ?_
  rw [mem_Ici, ← lengthParam_polar rfl _ (det_project_pos hd), lengthParam, add_sub_cancel_right]
  exact gap_nonneg _

end Langlands.KazhdanPatterson.KPArchRadial
