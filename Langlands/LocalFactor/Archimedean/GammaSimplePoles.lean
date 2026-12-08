import Langlands.LocalFactor.Archimedean.Definitions
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Simple poles and reciprocal recurrences for the archimedean Gamma factors. -/

noncomputable section

namespace Langlands.LocalFactor

open scoped Topology

/-- A reciprocal entire factor has simple poles when each zero of its denominator is simple. -/
def ReciprocalEntire.HasSimplePoles (F : ReciprocalEntire) : Prop :=
  ∀ z, F.IsPole z → deriv F.denominator z ≠ 0

/-- The factor left after dividing the entire denominator by a simple linear zero is entire
and is nonzero at that zero. -/
theorem ReciprocalEntire.HasSimplePoles.factor {F : ReciprocalEntire}
    (hF : F.HasSimplePoles) {a : ℂ} (ha : F.IsPole a) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ q a ≠ 0 ∧
      ∀ z, F.denominator z = (z - a) * q z := by
  refine ⟨dslope F.denominator a, ?_, ?_, ?_⟩
  · rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr F.entire.differentiableOn
  · rw [dslope_same]
    exact hF a ha
  · intro z
    exact (sub_smul_dslope_of_zero ha z).symm

namespace Archimedean

/-- The recurrence for the entire reciprocal real Gamma factor holds at every argument. -/
theorem gammaReal_denominator_recurrence (z : ℂ) :
    gammaReal.denominator z = z * gammaReal.denominator (z + 2) / (2 * (Real.pi : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [zero_mul, zero_div]
    exact (gammaReal_isPole 0).2 ⟨0, by simp⟩
  · change (Complex.Gammaℝ z)⁻¹ = z * (Complex.Gammaℝ (z + 2))⁻¹ / (2 * (Real.pi : ℂ))
    rw [Complex.Gammaℝ_add_two hz]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hz, hp]

/-- The recurrence for the entire reciprocal complex Gamma factor holds at every argument. -/
theorem gammaComplex_denominator_recurrence (z : ℂ) :
    gammaComplex.denominator z = z * gammaComplex.denominator (z + 1) / (2 * (Real.pi : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [zero_mul, zero_div]
    exact (gammaComplex_isPole 0).2 ⟨0, by simp⟩
  · change (Complex.Gammaℂ z)⁻¹ = z * (Complex.Gammaℂ (z + 1))⁻¹ / (2 * (Real.pi : ℂ))
    rw [Complex.Gammaℂ_add_one hz]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hz, hp]

private theorem hasSimplePoles_of_recurrence {F : ReciprocalEntire} {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hFa : F.denominator a ≠ 0)
    (hrec : ∀ z, F.denominator z = z * F.denominator (z + a) / b)
    (hpoles : ∀ z, F.IsPole z ↔ ∃ n : ℕ, z = -((n : ℂ) * a)) :
    F.HasSimplePoles := by
  have hderiv (z : ℂ) : deriv F.denominator z =
      (F.denominator (z + a) + z * deriv F.denominator (z + a)) / b := by
    have hshift := (F.entire (z + a)).hasDerivAt.comp z ((hasDerivAt_id z).add_const a)
    have hdiff := ((hasDerivAt_id z).mul hshift).div_const b
    have heq : F.denominator = fun w => w * F.denominator (w + a) / b := funext hrec
    simpa [id, ← heq] using hdiff.deriv
  have hnonzero (n : ℕ) : deriv F.denominator (-((n : ℂ) * a)) ≠ 0 := by
    induction n with
    | zero =>
        simpa [hderiv 0] using div_ne_zero hFa hb
    | succ n ih =>
        have hprev : -((↑(n + 1) : ℂ) * a) + a = -((n : ℂ) * a) := by
          push_cast
          ring
        have hn : (↑(n + 1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hz : F.denominator (-((n : ℂ) * a)) = 0 :=
          (hpoles _).mpr ⟨n, rfl⟩
        rw [hderiv, hprev, hz, zero_add]
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn ha)) ih) hb
  intro z hz
  obtain ⟨n, rfl⟩ := (hpoles z).mp hz
  exact hnonzero n

/-- All poles of the real archimedean Gamma factor are simple. -/
theorem gammaReal_hasSimplePoles : gammaReal.HasSimplePoles := by
  refine hasSimplePoles_of_recurrence (a := 2) (by norm_num) ?_ ?_
    gammaReal_denominator_recurrence ?_
  · exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  · intro h
    obtain ⟨n, hn⟩ := (gammaReal_isPole 2).mp h
    have hr := congrArg Complex.re hn
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro z
    simpa [mul_comm] using gammaReal_isPole z

/-- All poles of the complex archimedean Gamma factor are simple. -/
theorem gammaComplex_hasSimplePoles : gammaComplex.HasSimplePoles := by
  refine hasSimplePoles_of_recurrence (a := 1) (by norm_num) ?_ ?_
    gammaComplex_denominator_recurrence ?_
  · exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  · intro h
    obtain ⟨n, hn⟩ := (gammaComplex_isPole 1).mp h
    have hr := congrArg Complex.re hn
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro z
    simpa using gammaComplex_isPole z

end Archimedean
end Langlands.LocalFactor
