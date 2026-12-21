import Langlands.Analysis.HeightShiftAtom
import Mathlib.Tactic.LinearCombination

/-! # Reflection from paired estimates on height translates -/
noncomputable section
open Langlands.Analysis
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {s : Fin b → ℂ} {R : ℝ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

def reflectedHeight (z : Z) : Z := fun i => -conj (z i)

/-- The squared evaluation is bounded by a constant times a uniform bound
for the product on a tuple and a permuted reflection of the tuple. -/
def HasPairedHeightBound (s : Z) (R : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ f ∈ heightShiftAlgebra b, ∀ B : ℝ, 0 ≤ B →
    (∀ z : Z, (∀ i, |(z i).re| ≤ R) → ∀ e : W, ‖f z‖ * ‖f (reflectedHeight z ∘ e)‖ ≤ B) →
    ‖f s‖ ^ 2 ≤ A * B

theorem HasPairedHeightBound.contractive (h : HasPairedHeightBound s R)
    {f : Z → ℂ} (hf : f ∈ heightShiftAlgebra b) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z : Z, (∀ i, |(z i).re| ≤ R) → ∀ e : W, ‖f z‖ * ‖f (reflectedHeight z ∘ e)‖ ≤ B) :
    ‖f s‖ ^ 2 ≤ B := by
  obtain ⟨A, hA, h⟩ := h
  by_contra! hn
  have hp := hB.trans_lt hn
  obtain ⟨n, ht⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hA) ((div_lt_one hp).mpr hn)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hp n) hA, one_mul, mul_comm] at ht
  have he := h (f ^ n) (pow_mem hf n) (B ^ n) (pow_nonneg hB n) (by
    intro z hz e
    rw [Pi.pow_apply, Pi.pow_apply, norm_pow, norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hb z hz e) n)
  rw [Pi.pow_apply, norm_pow, ← pow_mul, mul_comm n, pow_mul] at he
  exact ht.not_ge he

theorem HasPairedHeightBound.skew_nonpos (h : HasPairedHeightBound s R)
    {f : Z → ℂ} (hf : f ∈ heightShiftAlgebra b) {M : ℝ}
    (hb : ∀ z : Z, (∀ i, |(z i).re| ≤ R) → ‖f z‖ ≤ M)
    (he : ∀ z : Z, ∀ e : W, f (reflectedHeight z ∘ e) = -conj (f z)) :
    (f s).re ≤ 0 := by
  by_contra! hn
  let a := (M ^ 2 + 1) / (f s).re
  let g : Z → ℂ := fun z => a + f z
  have hg : g ∈ heightShiftAlgebra b := add_mem ((heightShiftAlgebra b).algebraMap_mem (a : ℂ)) hf
  have hbound : ‖g s‖ ^ 2 ≤ a ^ 2 + M ^ 2 := by
    apply h.contractive hg (by positivity)
    intro z hz e
    unfold g
    rw [he, show (a : ℂ) + -conj (f z) = conj (a - f z) by simp [sub_eq_add_neg],
      Complex.norm_conj, ← norm_mul, show ((a : ℂ) + f z) * (a - f z) = (a : ℂ) ^ 2 - f z ^ 2 by ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simp
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2
  have hmul : a * (f s).re = M ^ 2 + 1 := div_mul_cancel₀ _ hn.ne'
  have hr := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (g s)) 2
  rw [sq_abs] at hr
  simp only [g, Complex.add_re, Complex.ofReal_re] at hr hbound
  nlinarith [sq_nonneg (f s).re, sq_nonneg M]

theorem orbitSum_reflected (y : Y) (z : Z) (e : W) :
    heightOrbitSum y (reflectedHeight z ∘ e) = conj (heightOrbitSum (-y) z) := by
  rw [heightOrbitSum, heightOrbitSum, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun w => ?_
  simp only [heightShiftCharacter, Function.comp_apply, Equiv.coe_mulLeft, Equiv.Perm.mul_apply,
    reflectedHeight, Pi.neg_apply, Complex.ofReal_neg, ← Complex.exp_conj, map_neg, map_sum,
    map_mul, Complex.conj_ofReal, neg_mul, mul_neg]

private theorem strip_orbit_bound (y : Y) (R : ℝ) :
    ∃ B : ℝ, ∀ z : Z, (∀ i, |(z i).re| ≤ R) → ‖heightOrbitSum y z‖ ≤ B := by
  refine ⟨∑ _ : W, Real.exp (∑ i, R * |y i|), fun z hz => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  simp only [heightShiftCharacter, Complex.norm_exp, Complex.neg_re, Complex.re_sum,
    Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, ← Finset.sum_neg_distrib]
  apply Real.exp_le_exp.mpr
  refine Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz _) (abs_nonneg _)

theorem HasPairedHeightBound.reflection (h : HasPairedHeightBound s R) : HasHeightReflection s := by
  have he (y : Y) : heightOrbitSum y s = conj (heightOrbitSum (-y) s) := by
    let c := conj (heightOrbitSum y s - conj (heightOrbitSum (-y) s))
    let f := c • heightOrbitSum y - conj c • heightOrbitSum (-y)
    have hf : f ∈ heightShiftAlgebra b := sub_mem
      ((heightShiftAlgebra b).smul_mem (heightOrbitSum_mem y) c)
      ((heightShiftAlgebra b).smul_mem (heightOrbitSum_mem (-y)) (conj c))
    obtain ⟨M, hM⟩ := strip_orbit_bound y R
    obtain ⟨N, hN⟩ := strip_orbit_bound (-y) R
    have hr : (f s).re ≤ 0 := by
      apply h.skew_nonpos hf (M := ‖c‖ * M + ‖conj c‖ * N)
      · intro z hz
        simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        apply (norm_sub_le _ _).trans
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hN z hz) (norm_nonneg _))
      · intro z e
        simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, orbitSum_reflected, neg_neg,
          map_sub, map_mul, starRingEnd_self_apply]
        ring
    have hid : (f s).re = ‖heightOrbitSum y s - conj (heightOrbitSum (-y) s)‖ ^ 2 := by
      simp only [f, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.sub_im, Complex.conj_im]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (heightOrbitSum y s - conj (heightOrbitSum (-y) s))]))
  obtain ⟨e, he'⟩ := exists_perm_of_heightOrbitSum_eq (z := s) (s := reflectedHeight s)
    (fun y => (he y).trans (orbitSum_reflected y s (Equiv.refl _)).symm)
  exact ⟨e, fun i => congrFun he' i⟩

end Langlands.Global.GeneralLinearResidual
