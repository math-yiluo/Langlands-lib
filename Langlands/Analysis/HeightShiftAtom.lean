import Langlands.Analysis.HeightShiftCharacters
import Langlands.Analysis.BoundedEvaluationFibre

/-! # Atoms detected by exponential tests on a vertical strip -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ComplexConjugate
namespace Langlands.Analysis

variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
local notation "Z" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)

/-- The tuple is fixed up to permutation by reflection in the imaginary axis. -/
def HasHeightReflection (z : Z) : Prop := ∃ e : W, ∀ i, z (e i) = -conj (z i)

theorem HasHeightReflection.orbitSum {z : Z} (hz : HasHeightReflection z) (y : V) :
    heightOrbitSum (-y) z = conj (heightOrbitSum y z) := by
  obtain ⟨e, he⟩ := hz
  rw [heightOrbitSum, heightOrbitSum, map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun w => ?_
  simp only [heightShiftCharacter, Function.comp_apply, Equiv.coe_mulLeft, Equiv.Perm.mul_apply,
    he, Pi.neg_apply, Complex.ofReal_neg, neg_mul_neg, ← Complex.exp_conj, map_neg, map_sum,
    map_mul, Complex.conj_ofReal]

private theorem orbitSum_bound (y : V) (R : ℝ) :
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

private def orbitTest (j : V × Bool) (z : Z) : ℂ :=
  if j.2 then Complex.I * (heightOrbitSum j.1 z - heightOrbitSum (-j.1) z)
  else heightOrbitSum j.1 z + heightOrbitSum (-j.1) z

private theorem orbitTest_bound (j : V × Bool) (s : Z) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : Z, HasHeightReflection z → (∀ i, |(z i).re| ≤ R) →
      ∃ w : ℝ, orbitTest j z = w ∧ |w - (orbitTest j s).re| < B := by
  obtain ⟨C, hC⟩ := orbitSum_bound j.1 R
  refine ⟨2 * |C| + |(orbitTest j s).re| + 1, by positivity, fun z hz hr => ?_⟩
  have he : orbitTest j z = ((orbitTest j z).re : ℂ) := by
    apply Complex.ext
    · simp
    simp only [orbitTest, hz.orbitSum]
    split <;> simp
  refine ⟨_, he, (abs_sub _ _).trans_lt ?_⟩
  have hnorm : ‖orbitTest j z‖ ≤ 2 * |C| := by
    have hb := (hC z hr).trans (le_abs_self C)
    simp only [orbitTest, hz.orbitSum, two_mul]
    split
    · rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add hb (by simpa using hb))
    · exact (norm_add_le _ _).trans (add_le_add hb (by simpa using hb))
  linarith [(Complex.abs_re_le_norm (orbitTest j z)).trans hnorm]

private theorem orbitTest_mem (j : V × Bool) : orbitTest j ∈ heightShiftAlgebra r := by
  rcases j with ⟨y, _ | _⟩
  · exact add_mem (heightOrbitSum_mem y) (heightOrbitSum_mem (-y))
  · exact (heightShiftAlgebra r).smul_mem (sub_mem (heightOrbitSum_mem y) (heightOrbitSum_mem (-y))) Complex.I

private theorem orbitTest_eq {z s : Z} (h : ∀ j, orbitTest j z = orbitTest j s) :
    ∃ e : W, z ∘ e = s := by
  apply exists_perm_of_heightOrbitSum_eq
  intro y
  have hp := h (y, false)
  have hm := h (y, true)
  simp only [orbitTest, Bool.false_eq_true, ite_false, ite_true] at hp hm
  have hd := mul_left_cancel₀ Complex.I_ne_zero hm
  linear_combination hp / 2 + hd / 2

/-- On a finite measure with bounded real parts and permutation symmetry under
reflection, bounded evaluation forces a point mass in the target orbit. -/
theorem HasBoundedSquareEvaluation.heightShift_atom {μ : Measure (Fin r → ℂ)} [IsFiniteMeasure μ]
    {s : Z} (h : HasBoundedSquareEvaluation μ (heightShiftAlgebra r) s)
    (hr : ∀ᵐ z ∂μ, HasHeightReflection z) {R : ℝ} (hb : ∀ᵐ z ∂μ, ∀ i, |(z i).re| ≤ R) :
    ∃ (z : Z) (e : W), z ∘ e = s ∧ μ {z} ≠ 0 := by
  classical
  by_contra! hn
  have he : ∀ᵐ z ∂μ, ∀ e : W, z ∘ e ≠ s := by
    refine eventually_countable_forall.mpr fun e => ?_
    have heq : (s ∘ e.symm) ∘ e = s := by ext; simp
    have hne : ∀ᵐ z ∂μ, z ≠ s ∘ e.symm := by
      rw [ae_iff]
      simpa using hn _ _ heq
    filter_upwards [hne] with z hz hzs
    exact hz (by rw [← hzs]; ext; simp)
  obtain ⟨z, ⟨hz, _, _⟩, ht⟩ := h.exists_eq orbitTest orbitTest_mem
    (fun j => by unfold orbitTest; split <;> unfold heightOrbitSum heightShiftCharacter <;> fun_prop)
    (he.and (hr.and hb)) (fun j => by
      obtain ⟨B, hp, hB⟩ := orbitTest_bound j s R
      exact ⟨B, hp, fun z hz => hB z hz.2.1 hz.2.2⟩)
  obtain ⟨e, he⟩ := orbitTest_eq ht
  exact hz e he

end Langlands.Analysis
