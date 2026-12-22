import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Sign

/-! # Smoothness of signed phases on a real elliptic root line -/

noncomputable section
open Filter Set Complex
open scoped Topology ContDiff
namespace Langlands.Endoscopy.GeometricTransfer.RealRoot

/-- The angular character of the complex numbers, extended by zero. -/
def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- Smooth on a single neighbourhood of the origin, with agreement on
 the punctured line. No particular value is prescribed at zero. -/
def Extends (f : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, (∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g x) ∧ ∀ x : ℝ, x ≠ 0 → g x = f x

namespace Extends
variable {f g : ℝ → ℂ}

theorem congr (hf : Extends f) (h : ∀ x : ℝ, x ≠ 0 → f x = g x) : Extends g := by
  obtain ⟨u, hu, he⟩ := hf
  exact ⟨u, hu, fun x hx => (he x hx).trans (h x hx)⟩

theorem const (c : ℂ) : Extends (fun _ => c) :=
  ⟨_, Eventually.of_forall fun _ => contDiffAt_const, fun _ _ => rfl⟩

theorem mul (hf : Extends f) (hg : Extends g) : Extends (fun x => f x * g x) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, hd⟩ := hg
  exact ⟨fun x => u x * v x, (hu.and hv).mono fun _ h => h.1.mul h.2,
    fun x hx => congrArg₂ (· * ·) (he x hx) (hd x hx)⟩

theorem neighbourhood (hf : Extends f) : ∃ (g : ℝ → ℂ) (U : Set ℝ), IsOpen U ∧ 0 ∈ U ∧
    ContDiffOn ℝ ∞ g U ∧ ∀ x : ℝ, x ≠ 0 → g x = f x := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp hu
  exact ⟨u, U, ho, h0, fun x hx => (show ContDiffAt ℝ ∞ u x from hU hx).contDiffWithinAt, he⟩

end Extends

theorem phase_mul (z w : ℂ) : phase (z * w) = phase z * phase w := by
  simp only [phase, norm_mul, ofReal_mul, div_mul_div_comm]

theorem phase_real (x : ℝ) : phase (x : ℂ) = (Real.sign x : ℂ) := by
  rw [phase, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_neg h, Real.sign_of_neg h, ofReal_neg, div_neg, div_self (ofReal_ne_zero.mpr h.ne)]
    simp
  · simp [h]
  · rw [abs_of_pos h, Real.sign_of_pos h, div_self (ofReal_ne_zero.mpr h.ne'), ofReal_one]

theorem phase_smooth {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => phase (f y)) x := by
  have hn : ContDiffAt ℝ ∞ (fun y => (‖f y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hf.norm ℝ hne)
  simp only [phase, div_eq_mul_inv]
  exact hf.mul (hn.inv (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)))

/-- A denominator nonvanishing at zero contributes a smooth phase. -/
theorem phase_eventually {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {a : ℂ} (ha : a ≠ 0) : ∀ᶠ x : ℝ in 𝓝 0, ContDiffAt ℝ ∞ (fun y : ℝ => phase (a / f y)) x := by
  have hd : ContDiff ℝ ∞ (fun x : ℝ => f x) :=
    (hf.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hne : ∀ᶠ x : ℝ in 𝓝 0, f x ≠ 0 := hd.continuous.continuousAt.eventually_ne
    (by simpa using h0)
  filter_upwards [hne] with x hx
  refine phase_smooth (f := fun x : ℝ => a / f x) ?_ (div_ne_zero ha hx)
  simp only [div_eq_mul_inv]
  exact contDiffAt_const.mul (hd.contDiffAt.inv hx)

theorem nonsingular {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {a : ℂ} (ha : a ≠ 0) : Extends (fun x => phase (a / f x)) :=
  ⟨_, phase_eventually hf h0 ha, fun _ _ => rfl⟩

/-- Multiplying by the real root sign removes a simple zero from a
 holomorphic denominator before taking the phase. -/
theorem simple_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 0)
    (hd : deriv f 0 ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    Extends (fun x : ℝ => (Real.sign x : ℂ) * phase (a / f x)) := by
  have hs : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (c := 0) univ_mem).mpr hf.differentiableOn)
  have hn : dslope f 0 0 ≠ 0 := by rwa [dslope_same]
  refine (nonsingular hs hn ha).congr ?_
  intro x hx
  rw [← phase_real, ← phase_mul, dslope_of_ne _ (ofReal_ne_zero.mpr hx), slope_def_field, h0,
    sub_zero, sub_zero, div_div_eq_mul_div, mul_comm a, mul_div_assoc]

/-- Evaluation of a norm root at an exponential. Here `x` represents
 `i α_res(X)`, and `n` is the positive orbit length or twice that length. -/
def value (u : ℂ) (n : ℝ) (x : ℂ) : ℂ := u * Complex.exp (-I * n * x)

@[simp] theorem value_zero (u : ℂ) (n : ℝ) : value u n 0 = u := by simp [value]

theorem value_diff (u : ℂ) (n : ℝ) : Differentiable ℂ (value u n) := by
  unfold value
  fun_prop

theorem simple_value {u a : ℂ} (hu : u ≠ 0) (ha : a ≠ 0) {n : ℝ} (hn : 0 < n) :
    Extends (fun x : ℝ => (Real.sign x : ℂ) * phase (a / (value u n x - u))) := by
  refine simple_zero (f := fun x => value u n x - u) ((value_diff _ _).sub_const _) (by simp) ?_ ha
  have hd := ((((hasDerivAt_id' (0 : ℂ)).const_mul (-I * (n : ℂ))).cexp).const_mul u).sub_const u
  change deriv (fun x : ℂ => u * Complex.exp (-I * n * x) - u) 0 ≠ 0
  rw [hd.deriv]
  simp [hu, hn.ne', Complex.I_ne_zero]

/-- The two types of indivisible restricted roots in the elliptic table. -/
inductive Kind | one | two

/-- `u` is the norm-root value at the base point, `s` the dual norm-root
 value and `n` the length of the orbit on absolute roots. -/
structure Root where
  kind : Kind
  u : ℂ
  s : ℂ
  n : ℕ
  pos : 0 < n

namespace Root

variable (r : Root)

/-- Contribution to the source sign. -/
def sourceSign (x : ℝ) : ℂ :=
  if r.u = 1 then Real.sign x else match r.kind with
    | .one => 1
    | .two => if r.u = -1 then Real.sign (2 * x) else 1

/-- Contribution to the inverse stable sign in compatible coordinates. -/
def targetSign (x : ℝ) : ℂ :=
  match r.kind with
  | .one => if r.s = 1 ∧ r.u = 1 then Real.sign (r.n * x) else 1
  | .two => if r.s = 1 ∧ (r.u = 1 ∨ r.u = -1) then Real.sign (2 * r.n * x)
      else if r.s = -1 ∧ r.u = 1 then Real.sign (r.n * x) else 1

/-- The inverse root factor for `a = i` and the angular character. -/
def inverseII (x : ℝ) : ℂ :=
  if r.s = 1 then 1 else match r.kind with
    | .one => phase (I / (value r.u r.n x - 1))
    | .two => if r.s = -1 then phase (1 / (value r.u r.n x + 1))
        else phase (I / (value r.u r.n x ^ 2 - 1))

def term (x : ℝ) : ℂ := r.sourceSign x * r.targetSign x * r.inverseII x

private theorem scale_sign {a : ℝ} (ha : 0 < a) (x : ℝ) : Real.sign (a * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hx)]
  · simp [hx]
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos ha hx)]

private theorem sign_pair : Extends (fun x : ℝ => (Real.sign x : ℂ) * (Real.sign x : ℂ)) := by
  apply (Extends.const 1).congr
  intro x hx
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private theorem square_value (u : ℂ) (n : ℝ) (x : ℂ) :
    value u n x ^ 2 = value (u ^ 2) (2 * n) x := by
  rw [value, value, mul_pow, pow_two (exp _), ← exp_add]
  push_cast
  congr 2
  ring

private theorem square_simple {u : ℂ} (hu : u ^ 2 = 1) {n : ℝ} (hn : 0 < n) :
    Extends (fun x : ℝ => (Real.sign x : ℂ) * phase (I / (value u n x ^ 2 - 1))) := by
  simp only [square_value, hu]
  exact simple_value one_ne_zero I_ne_zero (by positivity)

/-- The product of the three root contributions extends smoothly in all
 cases of the table, including both singular norm values of a type two root. -/
theorem extends_term : Extends r.term := by
  have hn : 0 < (r.n : ℝ) := by exact_mod_cast r.pos
  have hn' : 0 < 2 * (r.n : ℝ) := by positivity
  have hm : (-1 : ℂ) ≠ 1 := by norm_num
  have hplus : r.u ≠ -1 → Extends (fun x : ℝ => phase (1 / (value r.u r.n x + 1))) := by
    intro hu
    exact nonsingular (f := fun x => value r.u r.n x + 1) ((value_diff _ _).add_const _)
      (by rw [value_zero]; exact mt eq_neg_of_add_eq_zero_left hu) one_ne_zero
  have hminus : r.u ≠ 1 → Extends (fun x : ℝ => phase (I / (value r.u r.n x - 1))) := by
    intro hu
    exact nonsingular (f := fun x => value r.u r.n x - 1) ((value_diff _ _).sub_const _)
      (by rw [value_zero]; exact sub_ne_zero.mpr hu) I_ne_zero
  have hsquare : r.u ≠ 1 → r.u ≠ -1 →
      Extends (fun x : ℝ => phase (I / (value r.u r.n x ^ 2 - 1))) := by
    intro hu hv
    exact nonsingular (f := fun x => value r.u r.n x ^ 2 - 1)
      (((value_diff _ _).pow 2).sub_const _)
      (by rw [value_zero]; exact sub_ne_zero.mpr (mt sq_eq_one_iff.mp (not_or.mpr ⟨hu, hv⟩)))
      I_ne_zero
  unfold term sourceSign targetSign inverseII
  cases hk : r.kind with
  | one =>
    by_cases hu : r.u = 1 <;> by_cases hs : r.s = 1 <;>
      simp [hu, hs, scale_sign hn]
    · exact sign_pair
    · exact simple_value one_ne_zero I_ne_zero hn
    · exact Extends.const 1
    · exact hminus hu
  | two =>
    by_cases hu : r.u = 1
    · by_cases hs : r.s = 1
      · simpa [hu, hs, scale_sign hn'] using sign_pair
      by_cases ht : r.s = -1
      · simpa [hu, ht, hm, scale_sign hn] using sign_pair.mul (hplus (by rw [hu]; exact Ne.symm hm))
      · simp [hu, hs, ht]
        exact square_simple (by norm_num) hn
    by_cases hv : r.u = -1
    · by_cases hs : r.s = 1
      · simpa [hv, hs, hm, scale_sign hn', scale_sign (show (0 : ℝ) < 2 by norm_num)] using sign_pair
      by_cases ht : r.s = -1
      · simpa [hv, ht, hm, scale_sign (show (0 : ℝ) < 2 by norm_num), sub_neg_eq_add]
          using simple_value (u := -1) (by norm_num) (a := 1) one_ne_zero hn
      · simp [hv, hs, ht, hm, scale_sign (show (0 : ℝ) < 2 by norm_num)]
        exact square_simple (by norm_num) hn
    by_cases hs : r.s = 1
    · simp [hu, hv, hs]
      exact Extends.const 1
    by_cases ht : r.s = -1
    · simpa [hu, hv, ht, hm] using hplus hv
    · simpa [hu, hv, hs, ht] using hsquare hu hv

/-- The excluded hyperplane occurs precisely for a root of the source
 centralizer at the base point. -/
def wall : Prop := r.u = 1 ∨ (r.kind = .two ∧ r.u = -1)

theorem smooth_off_wall (h : ¬ r.wall) : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ r.term x := by
  obtain ⟨hu, hv⟩ := not_or.mp h
  have hc : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun _ : ℝ => (1 : ℂ)) x :=
    Eventually.of_forall fun _ => contDiffAt_const
  unfold term sourceSign targetSign inverseII
  cases hk : r.kind with
  | one =>
    by_cases hs : r.s = 1
    · simpa [hu, hs] using hc
    · simpa [hu, hs] using phase_eventually (f := fun x => value r.u r.n x - 1)
        ((value_diff _ _).sub_const _) (by rw [value_zero]; exact sub_ne_zero.mpr hu) I_ne_zero
  | two =>
    have hm : r.u ≠ -1 := fun e => hv ⟨hk, e⟩
    by_cases hs : r.s = 1
    · simpa [hu, hm, hs] using hc
    by_cases ht : r.s = -1
    · simpa [hu, hm, ht, show (-1 : ℂ) ≠ 1 by norm_num] using
        phase_eventually (f := fun x => value r.u r.n x + 1)
        ((value_diff _ _).add_const _) (by rw [value_zero]; exact mt eq_neg_of_add_eq_zero_left hm)
        (a := 1) one_ne_zero
    · simpa [hu, hm, hs, ht] using phase_eventually (f := fun x => value r.u r.n x ^ 2 - 1)
        (((value_diff _ _).pow 2).sub_const _)
        (by rw [value_zero]; exact sub_ne_zero.mpr (mt sq_eq_one_iff.mp (not_or.mpr ⟨hu, hm⟩)))
        I_ne_zero

theorem extension : ∃ g : ℝ → ℂ, (∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g x) ∧
    ∀ x, (r.wall → x ≠ 0) → g x = r.term x := by
  by_cases hw : r.wall
  · obtain ⟨g, hg, he⟩ := r.extends_term
    exact ⟨g, hg, fun x hx => he x (hx hw)⟩
  · exact ⟨r.term, r.smooth_off_wall hw, fun _ _ => rfl⟩

end Root
end Langlands.Endoscopy.GeometricTransfer.RealRoot
