import Mathlib.RingTheory.Nilpotent.Exp
import Langlands.Endoscopy.Tempered.SplitCentralizerStatement

noncomputable section
namespace Langlands.Endoscopy.SplitBC
universe u

/-- Stabilizer of a matrix under conjugation by the classical group. -/
def pointCentralizer {F : Type u} [Field F] {b : Family} {n : ℕ} (Y : Mat b n F) :
    Subgroup (points b n F) where
  carrier := {g | g.val.val * Y = Y * g.val.val}
  one_mem' := by change 1 * Y = Y * 1; simp
  mul_mem' {g h} hg hh := (show Commute g.val.val Y from hg).mul_left hh
  inv_mem' {g} hg := by
    change g.val.val * Y = Y * g.val.val at hg
    change (g.val⁻¹).val * Y = Y * (g.val⁻¹).val
    calc
      _ = (g.val⁻¹).val * (Y * g.val.val) * (g.val⁻¹).val := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [← hg, Units.inv_mul_cancel_left]

/-- The exponential parametrizes the subgroup of the point centralizer whose diagonal
entries are one. All elements of the stabilizer have diagonal entries in `{1,-1}`. -/
def SplitCentralizerExpStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ) (c : Fin n → F),
    (∀ i, c i ≠ 0) →
    let Y := ∑ i : Fin n, c i • negativeSimple b F i
    (∀ X : lieCentralizer Y, X.val ^ size b n = 0) ∧
    (∀ g : pointCentralizer Y, ∀ i, g.val.val.val i i = 1 ∨ g.val.val.val i i = -1) ∧
    ∃ E : Multiplicative (lieCentralizer Y) →* pointCentralizer Y,
      (∀ X, (E X).val.val.val = IsNilpotent.exp X.toAdd.val) ∧ Function.Injective E ∧
      ∀ g : pointCentralizer Y, g ∈ E.range ↔ ∀ i, g.val.val.val i i = 1

end Langlands.Endoscopy.SplitBC
