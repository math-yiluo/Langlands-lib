import Langlands.Representation.RealReductive.CasimirMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifting a Casimir multiplier by `Ω - w`

For a Casimir multiplier `α` with profile `h` (an even smooth function supported in
`[-r, r]`) and `w ∈ ℂ`, the profile `h'' - w h` is again even, smooth and supported in
`[-r, r]` (`CasimirMultiplier.shift`). Two integrations by parts against `x ↦ e^{s x}` give
`∫ h''(x) e^{s x} dx = s² ∫ h(x) e^{s x} dx`, so the transform of the shifted multiplier is
`H_{h'' - w h}(z) = (z - w) H_h(z)` (`CasimirMultiplier.transform_shift`). Iterating, any
polynomial factor can be put in front of a transform (`CasimirMultiplier.shiftList`,
`CasimirMultiplier.transform_shiftList`).
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Langlands.RealReductive

set_option autoImplicit false

namespace CasimirMultiplier

/-- One integration by parts against `x ↦ e^{s x}`: for `p` continuously differentiable with
compact support, `∫ p'(x) e^{s x} dx = -s ∫ p(x) e^{s x} dx`. -/
theorem integral_deriv_mul_cexp {p : ℝ → ℂ} (hp : ContDiff ℝ 1 p) (hpc : HasCompactSupport p)
    (s : ℂ) :
    ∫ x : ℝ, deriv p x * Complex.exp (s * x) = -(s * ∫ x : ℝ, p x * Complex.exp (s * x)) := by
  have he : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => Complex.exp (s * y)) (s * Complex.exp (s * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℂ => s * y) s (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul s
    have h2 := h1.cexp.comp_ofReal
    simpa [mul_comm] using h2
  have hpd : ∀ x, HasDerivAt p (deriv p x) x := fun x =>
    ((hp.differentiable one_ne_zero) x).hasDerivAt
  have hcont_e : Continuous fun x : ℝ => Complex.exp (s * x) := by fun_prop
  have hdp : Continuous (deriv p) := hp.continuous_deriv le_rfl
  have hint1 : Integrable ((fun x : ℝ => Complex.exp (s * x)) * deriv p) :=
    (hcont_e.mul hdp).integrable_of_hasCompactSupport hpc.deriv.mul_left
  have hint2 : Integrable ((fun x : ℝ => s * Complex.exp (s * x)) * p) :=
    ((continuous_const.mul hcont_e).mul hp.continuous).integrable_of_hasCompactSupport
      hpc.mul_left
  have hint3 : Integrable ((fun x : ℝ => Complex.exp (s * x)) * p) :=
    (hcont_e.mul hp.continuous).integrable_of_hasCompactSupport hpc.mul_left
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => he x)
    (fun x _ => hpd x) hint1 hint2 hint3
  calc ∫ x : ℝ, deriv p x * Complex.exp (s * x)
      = ∫ x : ℝ, Complex.exp (s * x) * deriv p x := by
        congr 1
        ext x
        ring
    _ = -∫ x : ℝ, s * Complex.exp (s * x) * p x := key
    _ = -(s * ∫ x : ℝ, p x * Complex.exp (s * x)) := by
        rw [← integral_const_mul]
        congr 2
        ext x
        ring

/-- Two integrations by parts: `∫ p''(x) e^{s x} dx = s² ∫ p(x) e^{s x} dx` for `p` smooth with
compact support. -/
theorem integral_deriv_deriv_mul_cexp {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hpc : HasCompactSupport p) (s : ℂ) :
    ∫ x : ℝ, deriv (deriv p) x * Complex.exp (s * x) =
      s ^ 2 * ∫ x : ℝ, p x * Complex.exp (s * x) := by
  have hdp : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.mp hp).2
  rw [integral_deriv_mul_cexp (hdp.of_le (by exact_mod_cast le_top)) hpc.deriv s,
    integral_deriv_mul_cexp (hp.of_le (by exact_mod_cast le_top)) hpc s]
  ring

/-- The derivative of a function supported in `[-r, r]` is supported in `[-r, r]`. -/
theorem support_deriv_subset_Icc {p : ℝ → ℂ} {r : ℝ}
    (hp : Function.support p ⊆ Set.Icc (-r) r) : Function.support (deriv p) ⊆ Set.Icc (-r) r :=
  support_deriv_subset.trans (closure_minimal hp isClosed_Icc)

/-- The profile of a Casimir multiplier has compact support. -/
theorem hasCompactSupport_profile (α : CasimirMultiplier) : HasCompactSupport α.profile :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc α.support_profile_subset

/-- **The shifted multiplier** with profile `h'' - w h`, where `h` is the profile of `α`. -/
def shift (α : CasimirMultiplier) (w : ℂ) : CasimirMultiplier where
  profile x := deriv (deriv α.profile) x - w * α.profile x
  radius := α.radius
  radius_nonneg := α.radius_nonneg
  contDiff_profile :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp α.contDiff_profile).2).2).sub
      (contDiff_const.mul α.contDiff_profile)
  profile_neg x := by
    have h1 : ∀ y, deriv α.profile (-y) = -deriv α.profile y := fun y => by
      have h := congrArg (fun q : ℝ → ℂ => deriv q y)
        (funext α.profile_neg : (fun x => α.profile (-x)) = α.profile)
      simp only [deriv_comp_neg] at h
      rw [← h, neg_neg]
    have h2 : deriv (deriv α.profile) (-x) = deriv (deriv α.profile) x := by
      have h := congrArg (fun q : ℝ → ℂ => deriv q x)
        (funext fun y => (h1 y).trans rfl : (fun y => deriv α.profile (-y)) =
          fun y => -deriv α.profile y)
      simp only [deriv_comp_neg, deriv.fun_neg] at h
      exact neg_injective h
    rw [h2, α.profile_neg]
  support_profile_subset := by
    intro x hx
    by_contra hx'
    apply hx
    have h1 : deriv (deriv α.profile) x = 0 := by
      by_contra h
      exact hx' (support_deriv_subset_Icc (support_deriv_subset_Icc α.support_profile_subset)
        (Function.mem_support.mpr h))
    have h2 : α.profile x = 0 := by
      by_contra h
      exact hx' (α.support_profile_subset (Function.mem_support.mpr h))
    simp [h1, h2]

/-- Shifting does not change the radius. -/
@[simp] theorem shift_radius (α : CasimirMultiplier) (w : ℂ) : (α.shift w).radius = α.radius :=
  rfl

/-- The principal square root squares back: `(z ^ (1/2))² = z`. -/
theorem sq_cpow_half (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at h

/-- **The transform of the shifted multiplier**: `H_{h'' - w h}(z) = (z - w) H_h(z)`. -/
theorem transform_shift (α : CasimirMultiplier) (w z : ℂ) :
    (α.shift w).transform z = (z - w) * α.transform z := by
  have hcont_e : Continuous fun x : ℝ => Complex.exp (z ^ (1 / 2 : ℂ) * x) := by fun_prop
  have hdd : ContDiff ℝ ∞ (deriv (deriv α.profile)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp α.contDiff_profile).2).2
  have hint1 : Integrable fun x : ℝ =>
      deriv (deriv α.profile) x * Complex.exp (z ^ (1 / 2 : ℂ) * x) :=
    (hdd.continuous.mul hcont_e).integrable_of_hasCompactSupport
      α.hasCompactSupport_profile.deriv.deriv.mul_right
  have hint2 : Integrable fun x : ℝ =>
      w * α.profile x * Complex.exp (z ^ (1 / 2 : ℂ) * x) :=
    ((continuous_const.mul α.contDiff_profile.continuous).mul
      hcont_e).integrable_of_hasCompactSupport
      (α.hasCompactSupport_profile.mul_left.mul_right)
  simp only [transform, shift, sub_mul]
  rw [integral_sub hint1 hint2, integral_deriv_deriv_mul_cexp α.contDiff_profile
    α.hasCompactSupport_profile, sq_cpow_half]
  simp only [mul_assoc]
  rw [integral_const_mul]

/-- Shifting successively by the elements of a list. -/
def shiftList (α : CasimirMultiplier) : List ℂ → CasimirMultiplier
  | [] => α
  | w :: l => (α.shiftList l).shift w

/-- Shifting by a list does not change the radius. -/
@[simp] theorem shiftList_radius (α : CasimirMultiplier) (l : List ℂ) :
    (α.shiftList l).radius = α.radius := by
  induction l with
  | nil => rfl
  | cons w l ih => exact ih

/-- **The transform of an iterated shift**: shifting by `w₁, …, w_m` multiplies the transform
by `∏ᵢ (z - wᵢ)`. -/
theorem transform_shiftList (α : CasimirMultiplier) (l : List ℂ) (z : ℂ) :
    (α.shiftList l).transform z = (l.map fun w => z - w).prod * α.transform z := by
  induction l with
  | nil => simp [shiftList]
  | cons w l ih =>
    rw [shiftList, transform_shift, ih, List.map_cons, List.prod_cons, mul_assoc]

end CasimirMultiplier

end Langlands.RealReductive
