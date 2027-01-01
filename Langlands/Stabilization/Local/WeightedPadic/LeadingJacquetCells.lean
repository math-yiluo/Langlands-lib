import Langlands.Stabilization.Local.WeightedPadic.OpposedJacquet
import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells

/-! # From fixed orbit traces to comparison of the leading restrictions -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open TraceImage.Graded.Cells

universe u

/-- The expansion and its two orbit formulas suffice to compare the leading
restrictions for two charts with the same embedded Levi and origin. -/
def LeadingReduction : Prop :=
  Expansion.{u} → FullOrbit.{u} → ProperOrbit.{u} → LeadingComparison.{u}

#check LeadingReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
