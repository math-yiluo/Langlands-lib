import Langlands.Endoscopy.Weighted.CentralizerWeight

/-! # Chamber paths and projections of the orbit heights -/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily

universe e

/-- Cross walls from `P` to `Q` without changing the sign of any root twice.
The wall vector is simple in the chamber before the step. -/
structure ChamberPath {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : Finset E) (a : Submodule ℝ E) (P Q : Finset E) where
  length : ℕ
  chamber : Fin (length + 1) → Finset E
  wall : Fin length → a
  start : chamber 0 = P
  finish : chamber (Fin.last length) = Q
  valid : ∀ i, chamber i ∈ parabolics Φ a
  adjacent : ∀ i : Fin length, IsAdjacentAlong Φ a (chamber i.castSucc) (chamber i.succ) (wall i)
  leaving : ∀ i : Fin length, chamber i.castSucc \ chamber i.succ ⊆ P \ Q
  entering : ∀ i : Fin length, chamber i.succ \ chamber i.castSucc ⊆ Q \ P

/-- Every pair of chambers admits a path crossing only separating walls. -/
def ChamberPathStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ P ∈ parabolics Φ a, ∀ Q ∈ parabolics Φ a, Nonempty (ChamberPath Φ a P Q)

/-- If the negatives of the heights form a positive orthogonal set, the
same holds after projecting to each intermediate Levi space. -/
def CoarseHeightsStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (H : Finset E → a), IsPositiveOrthogonalSet Φ a (-H) →
    ∀ L : leviSpaces Φ a, ∃ T : Finset E → L.val,
      IsPositiveOrthogonalSet Φ L.val (-T) ∧ HeightsUnder Φ Φ L.val a T H

def RaoChambersStatement : Prop := ChamberPathStatement.{e} ∧ CoarseHeightsStatement.{e}

end Langlands.Endoscopy.Weighted.Unramified
