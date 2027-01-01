import Langlands.Stabilization.Local.WeightedPadic.LeadingJacquetCellsProof
import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyExpansionProof
import Langlands.Stabilization.Local.WeightedPadic.FullOrbitProof
import Langlands.Stabilization.Local.WeightedPadic.GradedProperOrbitProof

/-! # Independence of the leading Jacquet terms from the restricting parabolic -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation

universe u

/-- Two restrictions at the same embedded Levi and twisting origin agree modulo
induction from smaller sources in the indicated dimension range. -/
theorem leadingComparison : LeadingComparison.{u} :=
  leadingReduction Graded.Cells.expansion Graded.Cells.fullOrbit Graded.Cells.properOrbit

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
