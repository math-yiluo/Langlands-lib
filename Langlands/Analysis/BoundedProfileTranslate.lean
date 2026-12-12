import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Differentiation of a translated profile in the supremum norm -/

noncomputable section

open Asymptotics Filter Set
open scoped BoundedContinuousFunction Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {Z : Type*} [TopologicalSpace Z]

/-- Evaluate a bounded profile at the displacement of a continuous real function from `t`. -/
def translateProfile (φ : ℝ →ᵇ ℝ) (q : C(Z, ℝ)) (t : ℝ) : Z →ᵇ ℝ :=
  φ.compContinuous ⟨fun z => q z - t, q.continuous.sub continuous_const⟩

@[simp] theorem translateProfile_apply (φ : ℝ →ᵇ ℝ) (q : C(Z, ℝ)) (t : ℝ) (z : Z) :
    translateProfile φ q t z = φ (q z - t) :=
  rfl

private theorem norm_profile_remainder_le {φ φ' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    {K : ℝ} (hK : 0 ≤ K) (hLip : ∀ x y, ‖φ' y - φ' x‖ ≤ K * ‖y - x‖) (x h : ℝ) :
    ‖φ (x + h) - φ x - h * φ' x‖ ≤ K * ‖h‖ ^ 2 := by
  let g (s : ℝ) := φ (x + s * h) - h * s * φ' x
  have hg (s : ℝ) : HasDerivAt g ((φ' (x + s * h) - φ' x) * h) s := by
    have h₁ : HasDerivAt (fun y => φ (x + y * h)) (φ' (x + s * h) * h) s := by
      simpa only [Function.comp_def, id_eq, one_mul] using
        (hφ (x + s * h)).comp s (((hasDerivAt_id s).mul_const h).const_add x)
    have h₂ : HasDerivAt (fun y => h * y * φ' x) (h * φ' x) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul h).mul_const (φ' x)
    rw [sub_mul, mul_comm (φ' x) h]
    exact h₁.sub h₂
  have hb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖(φ' (x + s * h) - φ' x) * h‖ ≤ K * ‖h‖ ^ 2 := by
    have hs' : ‖s‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2.le
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (hLip x (x + s * h)) (norm_nonneg h)).trans ?_
    rw [show x + s * h - x = s * h by ring, norm_mul]
    calc
      K * (‖s‖ * ‖h‖) * ‖h‖ ≤ K * (1 * ‖h‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' (norm_nonneg h)) hK)
          (norm_nonneg h)
      _ = K * ‖h‖ ^ 2 := by ring
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hg s).hasDerivWithinAt) hb
  simpa only [g, one_mul, mul_one, zero_mul, mul_zero, add_zero, sub_zero, sub_right_comm] using hseg

/-- The derivative of the translated profile in the supremum norm, for a Lipschitz first
derivative. The estimate is uniform even when `q` is unbounded. -/
theorem hasDerivAt_translateProfile (φ φ' : ℝ →ᵇ ℝ) (q : C(Z, ℝ)) (t : ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    {K : ℝ} (hK : 0 ≤ K) (hLip : ∀ x y, ‖φ' y - φ' x‖ ≤ K * ‖y - x‖) :
    HasDerivAt (translateProfile φ q) (-translateProfile φ' q t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have he : (fun h => translateProfile φ q (t + h) - translateProfile φ q t -
      h • (-translateProfile φ' q t)) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    apply IsBigO.of_bound K
    filter_upwards with h
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hK (norm_nonneg _))).2 fun z => ?_
    change ‖φ (q z - (t + h)) - φ (q z - t) - h * (-φ' (q z - t))‖ ≤ K * ‖h ^ 2‖
    rw [show q z - (t + h) = q z - t + (-h) by ring,
      show h * (-φ' (q z - t)) = (-h) * φ' (q z - t) by ring, norm_pow]
    simpa only [norm_neg] using norm_profile_remainder_le hφ hK hLip (q z - t) (-h)
  exact he.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

private theorem hasCompactSupport_deriv_smoothTransition :
    HasCompactSupport (deriv Real.smoothTransition) := by
  have hs : Function.support (deriv Real.smoothTransition) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra hn
    have hzero : deriv Real.smoothTransition x = 0 := by
      rcases lt_or_ge x 0 with h | h
      · apply ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [gt_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le
      · have h' : 1 < x := lt_of_not_ge (fun hx' => hn ⟨h, hx'⟩)
        apply ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [lt_mem_nhds h'] with y hy
        exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hy).le
    exact hx hzero
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

/-- The smooth transition from zero to one as a bounded profile. -/
def smoothTransitionProfile : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup Real.smoothTransition
    Real.smoothTransition.continuous 1 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact Real.smoothTransition.le_one x

private theorem continuous_smoothTransitionSlope : Continuous (deriv Real.smoothTransition) :=
  Real.smoothTransition.contDiff.continuous_deriv_one

/-- The first derivative of the smooth transition as a bounded profile. -/
def smoothTransitionSlopeProfile : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (deriv Real.smoothTransition)
    continuous_smoothTransitionSlope
    (hasCompactSupport_deriv_smoothTransition.exists_bound_of_continuous
      continuous_smoothTransitionSlope).choose
    (hasCompactSupport_deriv_smoothTransition.exists_bound_of_continuous
      continuous_smoothTransitionSlope).choose_spec

@[simp] theorem smoothTransitionProfile_apply (x : ℝ) :
    smoothTransitionProfile x = Real.smoothTransition x :=
  rfl

@[simp] theorem smoothTransitionSlopeProfile_apply (x : ℝ) :
    smoothTransitionSlopeProfile x = deriv Real.smoothTransition x :=
  rfl

theorem hasDerivAt_smoothTransitionTranslate (q : C(Z, ℝ)) (t : ℝ) :
    HasDerivAt (translateProfile smoothTransitionProfile q)
      (-translateProfile smoothTransitionSlopeProfile q t) t := by
  have h₁ : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).deriv'
  obtain ⟨K, hK⟩ := hasCompactSupport_deriv_smoothTransition.deriv.exists_bound_of_continuous
    h₁.continuous_deriv_one
  refine hasDerivAt_translateProfile _ _ _ _ ?_ ((norm_nonneg _).trans (hK 0)) ?_
  · exact fun x =>
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero x).hasDerivAt
  · intro x y
    exact convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => h₁.differentiable one_ne_zero z) (fun z _ => hK z) trivial trivial

end Langlands.Analysis
