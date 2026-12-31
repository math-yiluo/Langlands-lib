import Langlands.Analysis.ContinuousCharacterReal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Spectral bounds from translations of scalar Laplace eigenfunctions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Module Submodule
namespace Langlands.Analysis

variable {V : Type*} [AddCommGroup V]

/-- A nonzero finite-dimensional translation invariant space of complex
functions contains a character. The character is normalized at the origin. -/
theorem exists_character_of_shift_invariant (W : Submodule ℂ (V → ℂ))
    [FiniteDimensional ℂ W] (hne : W ≠ ⊥)
    (hshift : ∀ f ∈ W, ∀ a, (fun x => f (a + x)) ∈ W) :
    ∃ f ∈ W, f 0 = 1 ∧ ∀ a x, f (a + x) = f a * f x := by
  classical
  let Good (U : Submodule ℂ (V → ℂ)) : Prop := U ≤ W ∧ U ≠ ⊥ ∧
    ∀ f ∈ U, ∀ a, (fun x => f (a + x)) ∈ U
  have h : ∃ n : ℕ, ∃ U, Good U ∧ finrank ℂ U = n := ⟨_, W, ⟨le_rfl, hne, hshift⟩, rfl⟩
  obtain ⟨U, hU, hdim⟩ := Nat.find_spec h
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU.1
  let : Nontrivial U := U.nontrivial_iff_ne_bot.mpr hU.2.1
  have scalar (a : V) : ∃ c : ℂ, ∀ f ∈ U, ∀ x, f (a + x) = c * f x := by
    let T : Module.End ℂ U := {
      toFun f := ⟨fun x => f.val (a + x), hU.2.2 _ f.property a⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    obtain ⟨c, hc⟩ := T.exists_eigenvalue
    obtain ⟨g, hg⟩ := hc.exists_hasEigenvector
    let B : Submodule ℂ (V → ℂ) := {
      carrier := {f | f ∈ U ∧ ∀ x, f (a + x) = c * f x}
      zero_mem' := ⟨U.zero_mem, fun x => (mul_zero _).symm⟩
      add_mem' := fun {f g} hf hg => ⟨U.add_mem hf.1 hg.1, fun x => by
        simp only [Pi.add_apply, hf.2, hg.2, mul_add]⟩
      smul_mem' := fun t f hf => ⟨U.smul_mem t hf.1, fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, hf.2, mul_left_comm t c]⟩ }
    have hle : B ≤ U := fun _ hf => hf.1
    have hB : Good B := by
      refine ⟨hle.trans hU.1, ?_, fun f hf b => ⟨hU.2.2 _ hf.1 b, fun x => ?_⟩⟩
      · have hmem : g.val ∈ B := ⟨g.property, fun x =>
          congrFun (congrArg Subtype.val hg.apply_eq_smul) x⟩
        intro heq
        rw [heq, Submodule.mem_bot] at hmem
        exact hg.2 (Subtype.ext hmem)
      · change f (b + (a + x)) = c * f (b + x)
        rw [add_left_comm b a, hf.2]
    have heq : B = U := by
      by_contra hne'
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne')
      rw [hdim] at hlt
      exact (Nat.find_min' h (show ∃ U, Good U ∧ finrank ℂ U = finrank ℂ B from
        ⟨B, hB, rfl⟩)).not_gt hlt
    exact ⟨c, fun f hf => (show f ∈ B from heq.symm ▸ hf).2⟩
  obtain ⟨f, hf, hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.2.1
  have h0 : f 0 ≠ 0 := by
    intro hz
    apply hne'
    funext a
    obtain ⟨c, hc⟩ := scalar a
    simpa [hz] using hc f hf 0
  refine ⟨(f 0)⁻¹ • f, W.smul_mem _ (hU.1 hf), inv_mul_cancel₀ h0, ?_⟩
  intro a x
  obtain ⟨c, hc⟩ := scalar a
  have ha : f a = c * f 0 := by simpa using hc f hf 0
  simp only [Pi.smul_apply, smul_eq_mul, hc f hf, ha]
  field_simp

variable [Module ℝ V] {ι : Type*} [Fintype ι]

/-- Scalar solutions of the constant coefficient equation given by a sum of
second derivatives along the directions `v`. -/
def laplaceProfiles (v : ι → V) (q : ℂ) : Submodule ℂ (V → ℂ) where
  carrier := {f | (∀ x j, ContDiff ℝ 2 (fun t : ℝ => f (x + t • v j))) ∧
    ∀ x, ∑ j, deriv (deriv (fun t : ℝ => f (x + t • v j))) 0 = q * f x}
  zero_mem' := ⟨fun _ _ => contDiff_const, fun _ => by simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun x j => (hf.1 x j).add (hg.1 x j), fun x => ?_⟩
    simp only [Pi.add_apply, mul_add, ← hf.2 x, ← hg.2 x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let F := fun t : ℝ => f (x + t • v j)
    let G := fun t : ℝ => g (x + t • v j)
    have hF : ContDiff ℝ 2 F := hf.1 x j
    have hG : ContDiff ℝ 2 G := hg.1 x j
    have he : deriv (fun t => F t + G t) = fun t => deriv F t + deriv G t :=
      funext fun t => deriv_fun_add (hF.differentiable (by decide) t) (hG.differentiable (by decide) t)
    change deriv (deriv (fun t => F t + G t)) 0 = _
    rw [he]
    exact deriv_fun_add ((show ContDiff ℝ 1 (deriv F) from hF.deriv').differentiable (by decide) _)
      ((show ContDiff ℝ 1 (deriv G) from hG.deriv').differentiable (by decide) _)
  smul_mem' c f hf := by
    refine ⟨fun x j => contDiff_const.mul (hf.1 x j), fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field', ← Finset.mul_sum, hf.2 x]
    exact mul_left_comm _ _ _

/-- Growth along the nonnegative integral multiples of one direction. -/
def HasStepGrowth (v : V) (d : ℝ) (f : V → ℂ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, ‖f ((n : ℝ) • v)‖ ≤ B * Real.exp (d * n)

private theorem rate_le {a d : ℝ} (h : ∃ B : ℝ, ∀ n : ℕ,
    Real.exp (a * n) ≤ B * Real.exp (d * n)) : a ≤ d := by
  obtain ⟨B, hB⟩ := h
  by_contra! hh
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (a - d))
  have hb := (div_lt_iff₀ (sub_pos.mpr hh)).mp hn
  have he := (div_le_iff₀ (Real.exp_pos _)).mpr (hB n)
  rw [← Real.exp_sub] at he
  nlinarith [Real.add_one_le_exp (a * n - d * n)]

private theorem exp_second (a : ℂ) :
    deriv (deriv (fun t : ℝ => Complex.exp (a * t))) 0 = a ^ 2 := by
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (a * t))
      (Complex.exp (a * t) * a) t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp).const_mul a).cexp
  rw [show deriv (fun t : ℝ => Complex.exp (a * t)) = fun t : ℝ => Complex.exp (a * t) * a from
    funext fun t => (h t).deriv, ((h 0).mul_const a).deriv]
  simp [pow_two]

/-- The real part of a Laplace eigenvalue is bounded by the squared growth
rates. No independence or spanning assumption is imposed on the directions. -/
theorem laplaceProfiles.re_le {v : ι → V} {q : ℂ} {d : ι → ℝ}
    (W : Submodule ℂ (V → ℂ)) [FiniteDimensional ℂ W]
    (hshift : ∀ f ∈ W, ∀ a, (fun x => f (a + x)) ∈ W)
    (hbound : ∀ f ∈ W, ∀ j, HasStepGrowth (v j) (d j) f ∧ HasStepGrowth (-v j) (d j) f)
    {f : V → ℂ} (hW : f ∈ W) (hp : f ∈ laplaceProfiles v q) (hne : f ≠ 0) :
    q.re ≤ ∑ j, d j ^ 2 := by
  let U := W ⊓ laplaceProfiles v q
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le (show U ≤ W from inf_le_left)
  have hu : U ≠ ⊥ := by
    intro heq
    have hm : f ∈ U := ⟨hW, hp⟩
    rw [heq, Submodule.mem_bot] at hm
    exact hne hm
  have ht (g) (hg : g ∈ U) (a : V) : (fun x => g (a + x)) ∈ U := by
    refine ⟨hshift _ hg.1 a, fun x j => ?_, fun x => ?_⟩
    · simpa only [add_assoc] using hg.2.1 (a + x) j
    · simpa only [add_assoc] using hg.2.2 (a + x)
  obtain ⟨g, hg, h0, hm⟩ := exists_character_of_shift_invariant U hu ht
  have hq := hg.2.2 0
  simp only [zero_add, h0, mul_one] at hq
  rw [← hq, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hc : Continuous (fun t : ℝ => g (t • v j)) := by
    simpa using (hg.2.1 0 j).continuous
  obtain ⟨a, ha⟩ := Langlands.ContinuousCharacterReal.exists_eq_exp hc
    (by simpa using h0) (fun s t => by rw [add_smul, hm])
  have hnorm (t : ℝ) : ‖g (t • v j)‖ = Real.exp (a.re * t) := by
    rw [ha t, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  obtain ⟨⟨B, hB⟩, ⟨C, hC⟩⟩ := hbound g hg.1 j
  have hpos : a.re ≤ d j := rate_le ⟨B, fun n => (hnorm _).symm.le.trans (hB n)⟩
  have hneg : -a.re ≤ d j := by
    apply rate_le
    refine ⟨C, fun n => ?_⟩
    simpa only [smul_neg, ← neg_smul, hnorm, mul_neg, neg_mul] using hC n
  rw [funext ha, exp_second, pow_two, Complex.mul_re]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpos) (sub_nonneg.mpr hneg), sq_nonneg a.im]

end Langlands.Analysis
