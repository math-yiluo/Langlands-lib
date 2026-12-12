import Langlands.Analysis.DixmierMalliavin.KernelProduct
import Langlands.Representation.RealReductive.CasimirMultiplierInterpolationStatement
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Proof of finite interpolation of Casimir multipliers -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Langlands.RealReductive

namespace CasimirMultiplier

private theorem profile_tsupport_subset (α : CasimirMultiplier) :
    tsupport α.profile ⊆ Set.Icc (-α.radius) α.radius :=
  closure_minimal α.support_profile_subset isClosed_Icc

private theorem compactSupport_profile (α : CasimirMultiplier) : HasCompactSupport α.profile :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (profile_tsupport_subset α)

private theorem twice_deriv_even (α : CasimirMultiplier) (x : ℝ) :
    deriv (deriv α.profile) (-x) = deriv (deriv α.profile) x := by
  have heven : (fun t => α.profile (-t)) = α.profile := funext α.profile_neg
  have hodd : (fun t => deriv α.profile (-t)) = fun t => -deriv α.profile t := by
    funext t
    have h := deriv_comp_neg α.profile t
    rw [heven] at h
    rw [h, neg_neg]
  have h := deriv_comp_neg (deriv α.profile) x
  rw [hodd] at h
  have hd : HasDerivAt (deriv α.profile) (deriv (deriv α.profile) x) x :=
    (((contDiff_infty_iff_deriv.mp α.contDiff_profile).2.differentiable (by simp)) x).hasDerivAt
  change deriv (-deriv α.profile) x = _ at h
  rw [hd.neg.deriv] at h
  exact neg_injective h.symm

private def multiplyTransform (α : CasimirMultiplier) (c : ℂ) : CasimirMultiplier where
  profile x := deriv (deriv α.profile) x - c * α.profile x
  radius := α.radius
  radius_nonneg := α.radius_nonneg
  contDiff_profile := (α.contDiff_profile.iterate_deriv 2).sub
    (contDiff_const.mul α.contDiff_profile)
  profile_neg x := by rw [twice_deriv_even, α.profile_neg]
  support_profile_subset := by
    intro x hx
    by_contra hxr
    apply hx
    have hp : α.profile x = 0 := by
      by_contra h
      exact hxr (α.support_profile_subset h)
    have hd : deriv (deriv α.profile) x = 0 := by
      by_contra h
      exact hxr (profile_tsupport_subset α (tsupport_deriv_subset (support_deriv_subset h)))
    simp [hp, hd]

private theorem contDiff_exp_linear (z : ℂ) :
    ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (z * x)) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem integrable_profile_mul_exp {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (z : ℂ) : Integrable (fun x : ℝ => f x * Complex.exp (z * x)) :=
  (hf.mul (contDiff_exp_linear z).continuous).integrable_of_hasCompactSupport hc.mul_right

private theorem transform_multiplyTransform (α : CasimirMultiplier) (c w : ℂ) :
    (multiplyTransform α c).transform w = (w - c) * α.transform w := by
  let z : ℂ := w ^ (1 / 2 : ℂ)
  let E : ℝ → ℂ := fun x => Complex.exp (z * x)
  have hE : ContDiff ℝ ∞ E := contDiff_exp_linear z
  have hz : z * z = w := by
    change (w ^ (1 / 2 : ℂ)) * (w ^ (1 / 2 : ℂ)) = w
    rw [← pow_two, ← Complex.cpow_mul_nat w (1 / 2 : ℂ) 2]
    norm_num
  have hE' (x : ℝ) : HasDerivAt E (z * E x) x := by
    simpa [E, mul_comm] using (((hasDerivAt_id' x).ofReal_comp.const_mul z).cexp)
  have hDeriv : deriv E = fun x => z * E x := funext fun x => (hE' x).deriv
  have hDeriv₂ (x : ℝ) : deriv (deriv E) x = w * E x := by
    rw [hDeriv, ((hE' x).const_mul z).deriv, ← mul_assoc, hz]
  have hTwo (f : ℝ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hp := compactSupport_profile α
  have hparts := Langlands.Analysis.DixmierMalliavin.Line.integral_iteratedDeriv_mul
    hE α.contDiff_profile hp 2
  rw [hTwo, hTwo, neg_one_sq, one_mul] at hparts
  have hsecond : (∫ x, deriv (deriv α.profile) x * E x) = w * ∫ x, α.profile x * E x := by
    calc
      (∫ x, deriv (deriv α.profile) x * E x) = ∫ x, E x * deriv (deriv α.profile) x := by
        simp_rw [mul_comm (deriv (deriv α.profile) _) (E _)]
      _ = ∫ x, deriv (deriv E) x * α.profile x := hparts.symm
      _ = w * ∫ x, α.profile x * E x := by
        rw [← integral_const_mul]
        congr 1
        funext x
        rw [hDeriv₂]
        ring
  change (∫ x, (deriv (deriv α.profile) x - c * α.profile x) * E x) =
    (w - c) * ∫ x, α.profile x * E x
  simp_rw [sub_mul, mul_assoc c]
  rw [integral_sub, hsecond, integral_const_mul]
  · exact integrable_profile_mul_exp (α.contDiff_profile.iterate_deriv 2).continuous hp.deriv.deriv z
  · exact (integrable_profile_mul_exp α.contDiff_profile.continuous hp z).const_mul c

private theorem exists_product_transform (S : Finset ℂ) (α : CasimirMultiplier) :
    ∃ β : CasimirMultiplier, β.radius = α.radius ∧
      ∀ w, β.transform w = (∏ c ∈ S, (w - c)) * α.transform w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨α, rfl, fun w => by simp⟩
  | @insert c S hc ih =>
    obtain ⟨β, hr, hβ⟩ := ih
    refine ⟨multiplyTransform β c, hr, fun w => ?_⟩
    rw [transform_multiplyTransform, hβ, Finset.prod_insert hc, mul_assoc]

end CasimirMultiplier

open CasimirMultiplier

theorem casimirMultiplierInterpolation : CasimirMultiplierInterpolationStatement := by
  classical
  intro S r hr hS
  choose α hαr hα using fun c : S => hS c c.2
  choose β hβr hβ using fun c : S => exists_product_transform (S.erase c.1) (α c)
  let d (c : S) : ℂ := (∏ y ∈ S.erase c.1, (c.1 - y))⁻¹
  have hβr' (c : S) : (β c).radius ≤ r := (hβr c).le.trans (hαr c)
  let γ : CasimirMultiplier := {
    profile := fun x => ∑ c ∈ S.attach, d c * (β c).profile x
    radius := r
    radius_nonneg := hr
    contDiff_profile := ContDiff.sum fun c _ => contDiff_const.mul (β c).contDiff_profile
    profile_neg := fun x => by simp only [CasimirMultiplier.profile_neg]
    support_profile_subset := by
      intro x hx
      by_contra hxr
      apply hx
      apply Finset.sum_eq_zero
      intro c _
      have hp : (β c).profile x = 0 := by
        by_contra h
        exact hxr (Set.Icc_subset_Icc (neg_le_neg (hβr' c)) (hβr' c)
          ((β c).support_profile_subset h))
      rw [hp, mul_zero] }
  refine ⟨γ, rfl, fun w hw => ?_⟩
  change (∫ x, (∑ c ∈ S.attach, d c * (β c).profile x) *
    Complex.exp (w ^ (1 / 2 : ℂ) * x)) = 1
  simp_rw [Finset.sum_mul, mul_assoc (d _)]
  rw [integral_finsetSum S.attach]
  · simp_rw [integral_const_mul]
    change (∑ c ∈ S.attach, d c * (β c).transform w) = 1
    let cw : S := ⟨w, hw⟩
    rw [Finset.sum_eq_single_of_mem cw (Finset.mem_attach S cw)]
    · have hne : (∏ y ∈ S.erase w, (w - y)) ≠ 0 := by
        exact Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
      rw [hβ, hα, mul_one]
      exact inv_mul_cancel₀ hne
    · intro c _ hcw
      have hwc : w ≠ (c : ℂ) := fun he => hcw (Subtype.ext he.symm)
      have hzero : (∏ y ∈ S.erase c.1, (w - y)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwc, hw⟩) (sub_self w)
      rw [hβ, hzero, zero_mul, mul_zero]
  · exact fun c _ =>
      (integrable_profile_mul_exp (β c).contDiff_profile.continuous (compactSupport_profile (β c)) _).const_mul _

end Langlands.RealReductive
