import Langlands.Stabilization.Descent.DescentWeak
import Mathlib.Data.Fin.VecNotation

/-! # The weak dimension estimate in the nonstandard induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentRank DescentStrict

/-- The full odd A case of rank three reaches the dimension at degree one. -/
theorem DescentRank.oddAEndpoint :
    let b : Fin 3 → ℚ := ![2, 2, 1]
    Profile b (.CB 3) ∧ Fits (.CB 3) (.oddA 3) 1 ∧ Full (.CB 3) (.oddA 3) ∧
    1 * cost b = 35 ∧ 1 * cost b = (Shape.oddA 3).dim ∧
    ¬ 1 * cost b < (Shape.oddA 3).dim ∧ 1 * cost b < (Shape.oddA 3).dim + 1 := by
  intro b
  have hcard : Nat.card {i // b i = 2} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hh : Finset.univ.filter (fun i => b i = 2) = {0, 1} := by
      ext i
      fin_cases i <;> norm_num [b]
    rw [hh]
    decide
  have hp : Profile b (.CB 3) := by
    refine ⟨by decide, by simp, 1, by decide, ⟨2, by decide⟩, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [b]
    · simpa using hcard
  have hc : cost b = 35 := by
    have hm : (fun i => ∃ j, b j < b i) = (fun i => b i = 2) := by
      funext i
      apply propext
      fin_cases i <;> norm_num [b, Fin.exists_fin_succ]
    have hn : ¬ ∃ i j, 2 * b i < b j := by
      norm_num [b, Fin.exists_fin_succ]
    simp only [cost, hm, hcard, ite_eq_right hn]
    simp
  refine ⟨hp, .oddC (by decide) (by decide), rfl, ?_⟩
  rw [hc]
  decide

theorem descentWeak : DescentWeakStatement := by
  intro hr hb hs
  have weakBound {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) {n : ℕ}
      (hw : Weak T n) : inductionBound T ≤ n := by
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨k, hk, hz | ⟨R, hf, ht⟩⟩ := hw i
    · rw [hb.1 _ _ hk, hz, Nat.mul_zero]
      exact Nat.zero_le _
    · rw [hb.1 _ _ hk]
      exact ((hs hr hb).1 R hf ht).1
  refine ⟨weakBound, ?_⟩
  intro hsub F _ _ V X hinner hpart
  have hl : limit X = X.dimSC + 1 := by simp [limit, hinner, hpart]
  refine ⟨hl, ?_⟩
  intro M J _ r c hbelow hw
  have hlt (j : J) : inductionBound (r j).T < limit X := by
    rw [hl]
    exact Nat.lt_succ_of_le (weakBound _ (hw j))
  exact ⟨hlt, hsub.2 M _ hbelow F V J r c hlt⟩

end Langlands.Stabilization.Descent
