import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof
import Langlands.Stabilization.Local.WeightedPadic.InductionRestrictionReductionProof
import Langlands.Stabilization.Local.WeightedPadic.InducedTempered

/-! # Restricting twisted traces by normalized induction -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open Aubert.General.RepresentedParabolic

universe u

private theorem from_criterion (criterion : NormalizedExponentAnalyticTemperedStatement.{u}) :
    InductionRestrictionStatement.{u} := by
  apply inductionRestrictionReduction
  intro F _ _ _ _ _ M N hM Q E _ _ Γ d _ τ R P _ hP s
  exact inducedTempered Q d τ R P hM hP s criterion

/-- Compatible induction lowers the proper layer, transports level bounds and
preserves polynomiality of trace forms under restriction. -/
theorem inductionRestriction : InductionRestrictionStatement.{u} :=
  from_criterion normalizedExponentAnalyticTempered

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
