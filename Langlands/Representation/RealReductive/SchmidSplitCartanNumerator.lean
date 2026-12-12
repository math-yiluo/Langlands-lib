import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # The Weyl numerator on a split Cartan in Schmid's character identity -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Classical

namespace Langlands.RealReductive

variable {W E : Type*} [Neg E]

/-- The numerator of Schmid's formula (72). The three maps `root`, `direct` and
`reflected` evaluate \(w^{-1}\gamma\), \(c_\gamma w\lambda\) and
\(c_\gamma s_\gamma w\lambda\), respectively. -/
def schmidSplitCartanNumerator (weyl : Finset W) (positive : Finset E)
    (root : W → E) (sign direct reflected : W → ℂ) : ℂ :=
  ∑ w ∈ weyl, sign w *
    (if root w ∈ positive then Complex.exp (direct w) else -Complex.exp (reflected w))

/-- Reversing one positive root leaves just the terms indexed by its two signs. -/
theorem schmidSplitCartanNumerator_sub_of_flip
    (weyl : Finset W) (S : Finset E) (β : E)
    (hβ : β ∉ S) (hnegβ : -β ∉ S) (hne : β ≠ -β)
    (root : W → E) (sign direct reflected : W → ℂ) :
    schmidSplitCartanNumerator weyl (insert β S) root sign direct reflected -
      schmidSplitCartanNumerator weyl (insert (-β) S) root sign direct reflected =
    ∑ w ∈ weyl.filter (fun w => root w = β ∨ root w = -β),
      sign w * (if root w = β then 1 else -1) *
        (Complex.exp (direct w) + Complex.exp (reflected w)) := by
  rw [schmidSplitCartanNumerator, schmidSplitCartanNumerator,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hpos : root w = β
  · simp [hpos, hβ, hne]
    ring
  · by_cases hneg : root w = -β
    · simp [hneg, hnegβ, Ne.symm hne]
      ring
    · simp [hpos, hneg]

/-- The symmetric Weyl denominator, evaluated with the Cayley-transformed root values. -/
def schmidSymmetricDenominator (positive : Finset E) (value : E → ℂ) : ℂ :=
  ∏ α ∈ positive, (Complex.exp (value α / 2) - Complex.exp (-(value α / 2)))

/-- In the symmetric denominator, replacing a root with its negative reverses the sign. -/
theorem schmidSymmetricDenominator_flip (S : Finset E) (β : E)
    (hβ : β ∉ S) (hnegβ : -β ∉ S) (value : E → ℂ) (hvalue : value (-β) = -value β) :
    schmidSymmetricDenominator (insert (-β) S) value =
      -schmidSymmetricDenominator (insert β S) value := by
  unfold schmidSymmetricDenominator
  rw [Finset.prod_insert hnegβ, Finset.prod_insert hβ, hvalue, neg_div, neg_neg]
  ring

/-- Schmid's formula (74) as a consequence of the two quotients in formula (72). -/
theorem schmidSplitCartanCharacter_sum_of_flip
    (weyl : Finset W) (S : Finset E) (β : E)
    (hβ : β ∉ S) (hnegβ : -β ∉ S) (hne : β ≠ -β)
    (root : W → E) (sign direct reflected : W → ℂ)
    (value : E → ℂ) (hvalue : value (-β) = -value β) (parity : ℂ) :
    parity * schmidSplitCartanNumerator weyl (insert β S) root sign direct reflected /
        schmidSymmetricDenominator (insert β S) value +
      parity * schmidSplitCartanNumerator weyl (insert (-β) S) root sign direct reflected /
        schmidSymmetricDenominator (insert (-β) S) value =
    parity * (∑ w ∈ weyl.filter (fun w => root w = β ∨ root w = -β),
        sign w * (if root w = β then 1 else -1) *
          (Complex.exp (direct w) + Complex.exp (reflected w))) /
      schmidSymmetricDenominator (insert β S) value := by
  rw [schmidSymmetricDenominator_flip S β hβ hnegβ value hvalue, div_neg,
    ← sub_eq_add_neg, ← sub_div, ← mul_sub,
    schmidSplitCartanNumerator_sub_of_flip weyl S β hβ hnegβ hne]

end Langlands.RealReductive
