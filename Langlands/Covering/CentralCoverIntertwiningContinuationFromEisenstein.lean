import Langlands.Covering.CentralCoverConstantTermSplitFiniteness
import Langlands.Covering.CentralCoverIntertwiningDifferenceReduction

/-! # Covering intertwining continuation from Eisenstein continuation -/

universe u v

namespace Langlands.Covering.CentralCover

/-- The regular-region difference-polynomial identity on the covering. -/
theorem coverIntertwiningConstantTermDifference :
    CoverIntertwiningConstantTermDifferenceStatement.{u, v} :=
  coverIntertwiningConstantTermDifference_of_splitComponentFiniteness
    coverConstantTermSplitComponentFiniteness

/-- Fréchet continuation of covering Eisenstein series gives weak continuation
of the covering intertwining operators. Regular-region finite span then gives
a finite meromorphic expansion. -/
def CoverIntertwiningContinuationFromEisensteinStatement : Prop :=
  CoverEisensteinMeromorphicContinuationStatement.{u, v} →
    CoverIntertwiningWeakMeromorphicContinuationStatement.{u, v} ∧
      (CoverIntertwiningFiniteSpanStatement.{u, v} →
        CoverIntertwiningMeromorphicContinuationStatement.{u, v})

theorem coverIntertwiningContinuationFromEisenstein :
    CoverIntertwiningContinuationFromEisensteinStatement.{u, v} := by
  intro hE
  have hWeak := coverIntertwiningWeakMeromorphicContinuation_of_difference
    hE coverIntertwiningConstantTermDifference
  exact ⟨hWeak, fun hFinite => coverIntertwiningMeromorphicContinuationReduction hFinite hWeak⟩

end Langlands.Covering.CentralCover
