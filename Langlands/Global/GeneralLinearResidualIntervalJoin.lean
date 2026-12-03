import Langlands.Global.GeneralLinearResidualIntervalParameters
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination

/-! # The residue plane for joining two consecutive intervals

With the same inducing block rank on the two intervals, the residue equation
sets their centre difference to half the total length. The weighted mean is
then the centre of the joined interval, and the rank-weighted central equation
is preserved.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

/-- The parameter array of an interval with a free complex centre. -/
def intervalArray (m : ℕ) (centre : ℂ) (i : Fin m) : ℂ :=
  (intervalExponent m i : ℂ) + centre

/-- The centre difference at which the last point of the first interval exceeds
the first point of the second by one. -/
def IntervalJoinPlane (m n : ℕ) :=
  {z : ℂ × ℂ // z.1 - z.2 = ((m + n : ℕ) : ℂ) / 2}

/-- The complex centre of the joined interval identifies the one-pair residue
plane with `ℂ`. The inverse takes the length-weighted mean. -/
def intervalJoinEquiv (m n : ℕ) (h : 0 < m + n) : ℂ ≃ IntervalJoinPlane m n where
  toFun c := ⟨(c + (n : ℂ) / 2, c - (m : ℂ) / 2), by push_cast; ring⟩
  invFun z := ((m : ℂ) * z.val.1 + (n : ℂ) * z.val.2) / ((m + n : ℕ) : ℂ)
  left_inv c := by
    have hden : ((m + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    dsimp
    apply (div_eq_iff hden).mpr
    push_cast
    ring
  right_inv z := by
    have hden : ((m + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have hz := z.property
    apply Subtype.ext
    apply Prod.ext
    · change ((m : ℂ) * z.val.1 + (n : ℂ) * z.val.2) / ((m + n : ℕ) : ℂ) + (n : ℂ) / 2 = z.val.1
      apply eq_sub_iff_add_eq.mp
      apply (div_eq_iff hden).mpr
      push_cast at hz ⊢
      linear_combination -(n : ℂ) * hz
    · change ((m : ℂ) * z.val.1 + (n : ℂ) * z.val.2) / ((m + n : ℕ) : ℂ) - (m : ℂ) / 2 = z.val.2
      apply (sub_eq_iff_eq_add).mpr
      apply (div_eq_iff hden).mpr
      push_cast at hz ⊢
      linear_combination (m : ℂ) * hz

/-- With both intervals nonempty, the equation of the join plane is equivalent
to the new adjacent shift being one at the join. -/
theorem mem_intervalJoinPlane_iff (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (z : ℂ × ℂ) :
    z.1 - z.2 = ((m + n : ℕ) : ℂ) / 2 ↔
      intervalArray m z.1 ⟨m - 1, by omega⟩ - intervalArray n z.2 ⟨0, hn⟩ = 1 := by
  have hm' : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
    exact_mod_cast (Nat.cast_sub (show 1 ≤ m from hm) :
      ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1)
  simp only [intervalArray, intervalExponent, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat,
    Nat.cast_zero, Nat.cast_add, hm']
  norm_num
  constructor <;> intro h <;> linear_combination h

/-- The two arrays on the join plane concatenate to the array with their common
rank and merged length. -/
theorem append_intervalArray_join (m n : ℕ) (c : ℂ) :
    Fin.append (intervalArray m (c + (n : ℂ) / 2)) (intervalArray n (c - (m : ℂ) / 2)) =
      intervalArray (m + n) c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    simp [intervalArray, intervalExponent, Nat.cast_add]
    ring
  · rw [Fin.append_right]
    simp [intervalArray, intervalExponent, Nat.cast_add]
    ring

/-- The contributions of two intervals of equal block rank to the central
equation sum to the contribution of the single joined interval. -/
theorem intervalJoinEquiv_weightedCentre (m n : ℕ) (h : 0 < m + n) (c d : ℂ) :
    (m : ℂ) * d * (intervalJoinEquiv m n h c).val.1 +
      (n : ℂ) * d * (intervalJoinEquiv m n h c).val.2 = ((m + n : ℕ) : ℂ) * d * c := by
  change (m : ℂ) * d * (c + (n : ℂ) / 2) + (n : ℂ) * d * (c - (m : ℂ) / 2) =
    ((m + n : ℕ) : ℂ) * d * c
  push_cast
  ring

end Langlands.Global.GeneralLinearResidual
