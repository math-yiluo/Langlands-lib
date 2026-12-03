import Langlands.Geometry.Building.KPMoyPrasadLieGradedStatements
import Langlands.Geometry.Building.KPMoyPrasadLiePeriodicProof
import Langlands.Geometry.Building.KPMoyPrasadGradedDualComparison

/-! # KP 13.2.6 and the algebraic form of KP 13.3.4 -/

noncomputable section

universe u

namespace Langlands.Geometry.Building

/-- The strict positive group is the kernel of parahoric reduction, and the reductive
quotient acts algebraically on each Lie and dual Lie grade at every real depth. -/
theorem moyPrasadReductiveQuotientGradedRepresentation :
    MoyPrasadReductiveQuotientGradedRepresentationStatement.{u} := by
  intro F _ _ _ _ G _ P hG hZ hU hOrder hP h x D hD Q hQ
  have hL := (moyPrasadLiePeriodic F G P hG hZ hU hOrder hP h).2
  refine ⟨P.positivePoints_eq_minimalCongruentMoyPrasadPlus hG hP h x D hD Q hQ, hL, fun r => ?_⟩
  exact ⟨P.moyPrasadGradedLieRepresentation hG hZ hU hOrder hP h x hD Q hQ hL r,
    P.moyPrasadGradedDualRepresentation hG hZ hU hOrder hP h x hD Q hQ hL r⟩

end Langlands.Geometry.Building
