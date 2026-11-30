import Langlands.Geometry.Building.KPMinimalCongruentCentralizerStatements

/-! # The minimal congruent centralizer filtration at depth zero -/

noncomputable section

universe u

namespace Langlands.Geometry.Building

/-- KP Lemma 9.8.1 at depth zero: `Z(F)_0 = Z(F)^0`. -/
theorem minimalCongruentCentralizerZero : MinimalCongruentCentralizerZeroStatement.{u} := by
  intro F _ _ _ _ G _ P
  exact P.minimalCongruentCentralizerPoints_zero

end Langlands.Geometry.Building
