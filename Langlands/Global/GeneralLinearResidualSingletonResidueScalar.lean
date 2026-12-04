import Langlands.Global.GeneralLinearResidualIntervalResidueScalar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The reversal scalar in a singleton residue -/

noncomputable section

open Filter Finset Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile regularizeSimplePoles_spec)

private theorem regularizedReversalScalar_eq_nested {n : ℕ} (Λ ε : ℂ → ℂ) (s : Fin n → ℂ) :
    regularizedReversalScalar Λ ε s =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then
        regularizedReversalFactor Λ ε (decide (i.val + 1 = j.val)) (s i - s j) else 1 := by
  rw [regularizedReversalScalar, reversalInversions, Finset.prod_filter,
    ← Finset.univ_product_univ, Finset.prod_product]

/-- In the reversal of a list with a new first position, the additional
factors pair the first position with each of the old positions. -/
theorem regularizedReversalScalar_cons {n : ℕ} (Λ ε : ℂ → ℂ) (z : ℂ) (s : Fin n → ℂ) :
    regularizedReversalScalar Λ ε (Fin.cons z s : Fin (n + 1) → ℂ) =
      (∏ j : Fin n, regularizedReversalFactor Λ ε (decide (j.val = 0)) (z - s j)) *
        regularizedReversalScalar Λ ε s := by
  rw [regularizedReversalScalar_eq_nested, regularizedReversalScalar_eq_nested, Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp only [lt_self_iff_false, ite_false, one_mul, Fin.succ_pos, ite_true, Fin.cons_zero,
      Fin.cons_succ]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    simp only [Fin.val_zero, Fin.val_succ, zero_add]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.not_lt_zero, ite_false, one_mul, Fin.succ_lt_succ_iff, Fin.cons_succ, Fin.val_succ]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h : i.val + 1 + 1 = j.val + 1 ↔ i.val + 1 = j.val := by omega
    simp only [h]

/-- The value of the adjacent-root regularization of the completed scalar
for an interval of length `n`. -/
def intervalReversalConstant (Λ ε : ℂ → ℂ) (n : ℕ) : ℂ :=
  regularizedReversalScalar Λ ε (fun j : Fin n => -(j.val : ℂ))

/-- The scalar between a singleton and an interval of length `n+1`,
cleared at the transverse equation `z = 1`. The variable `z` is the
difference of the singleton and the first coordinate in the interval. -/
def singletonJoinRegularizedScalar (Λ ε : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  regularizedReversalFactor Λ ε true z *
    ∏ j : Fin n, regularizedReversalFactor Λ ε false (z + (j.val : ℂ) + 1)

/-- Off the two exceptional points in the cleared numerator, the new first
row is the product of ordinary completed ratios times the residue equation. -/
theorem singletonJoinRegularizedScalar_eq_mul {Λ ε : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (n : ℕ) (z : ℂ) (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    singletonJoinRegularizedScalar Λ ε n z =
      (z - 1) * ∏ j : Fin (n + 1), Λ (z + j.val) /
        (Λ (z + j.val + 1) * ε (z + j.val)) := by
  have hreg := regularizeSimplePoles_spec hΛ.1 (fun s hs => ⟨(hΛ.2 s hs).1, (hΛ.2 s hs).2.1⟩)
  have hz : z ∉ ({0, 1} : Set ℂ) := by simp [h₀, h₁]
  rw [singletonJoinRegularizedScalar, Fin.prod_univ_succ]
  simp only [regularizedReversalFactor, ite_true, Fin.val_zero, Fin.val_succ,
    Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  rw [hreg.2.1 z hz, mul_assoc z, mul_div_cancel_left₀ _ h₀, mul_div_assoc]
  simp [mul_assoc, add_assoc]

/-- The holomorphic value at the singleton residue equals the ratio of
the new reversal constant to the old one. -/
theorem singletonJoinRegularizedScalar_at_one {Λ ε : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hR : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ Λ s ∧ Λ s ≠ 0)
    (hε : ∀ s : ℂ, AnalyticAt ℂ ε s ∧ ε s ≠ 0) (n : ℕ) :
    AnalyticAt ℂ (singletonJoinRegularizedScalar Λ ε n) 1 ∧
      singletonJoinRegularizedScalar Λ ε n 1 =
        intervalReversalConstant Λ ε (n + 2) / intervalReversalConstant Λ ε (n + 1) := by
  let s (j : Fin (n + 1)) : ℂ := -(j.val : ℂ)
  have hs : ∀ i j, i.val + 1 = j.val → s i - s j = 1 := by
    intro i j h
    simp only [s, ← h, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨_, hs₀, _⟩ := regularizedReversalScalar_on_interval hΛ hpole hR hε s hs
  have hsplit (z : ℂ) :
      regularizedReversalScalar Λ ε (Fin.cons z s : Fin (n + 2) → ℂ) =
        singletonJoinRegularizedScalar Λ ε n z * regularizedReversalScalar Λ ε s := by
    rw [regularizedReversalScalar_cons, Fin.prod_univ_succ, singletonJoinRegularizedScalar]
    simp only [s, Fin.val_zero, Fin.val_succ, Nat.cast_zero, neg_zero, sub_zero, ← Nat.succ_eq_add_one,
      Nat.succ_ne_zero, decide_true, decide_false, Nat.cast_succ,
      sub_neg_eq_add, add_assoc]
  have harray : (Fin.cons (1 : ℂ) s : Fin (n + 2) → ℂ) = fun j : Fin (n + 2) => 1 - (j.val : ℂ) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one, s]
      ring
  have hconsecutive : ∀ i j : Fin (n + 2), i.val + 1 = j.val →
      (Fin.cons (1 : ℂ) s : Fin (n + 2) → ℂ) i - (Fin.cons (1 : ℂ) s : Fin (n + 2) → ℂ) j = 1 := by
    intro i j hij
    rw [harray]
    push_cast [← hij]
    ring
  obtain ⟨ha, _, hval⟩ := regularizedReversalScalar_on_interval hΛ hpole hR hε
    (Fin.cons (1 : ℂ) s : Fin (n + 2) → ℂ) hconsecutive
  have hcons : AnalyticAt ℂ (fun z : ℂ => (Fin.cons z s : Fin (n + 2) → ℂ)) 1 := by
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact analyticAt_id
    · simpa only [Fin.cons_succ] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => s j) 1)
  have hquot (z : ℂ) : regularizedReversalScalar Λ ε (Fin.cons z s : Fin (n + 2) → ℂ) /
      regularizedReversalScalar Λ ε s = singletonJoinRegularizedScalar Λ ε n z := by
    rw [hsplit, mul_div_cancel_right₀ _ hs₀]
  have hhol := (ha.comp (f := fun z : ℂ => (Fin.cons z s : Fin (n + 2) → ℂ)) hcons).div_const
    (c := regularizedReversalScalar Λ ε s)
  exact ⟨hhol.congr (Filter.Eventually.of_forall hquot), by
    rw [← hquot, hval]
    rfl⟩

end Langlands.Global.GeneralLinearResidual
