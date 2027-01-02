import Langlands.Stabilization.Local.WeightedPadic.BlockComparisonProof
import Langlands.Stabilization.Local.WeightedPadic.BlockAssemblyProof
import Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof
import Langlands.Stabilization.Local.WeightedPadic.ClearingReductionProof
import Langlands.Stabilization.Local.WeightedPadic.ChamberClearingProof

/-! # Unitary regularity and comparison of twisted chamber operators -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v r

/-- The standard families give regular blocks at each compact-open level,
and their continued weights agree on common sections at every parameter. -/
theorem blockRegularity : BlockRegularityStatement.{u,v,r} :=
  blockComparison (blockAssembly standardIntertwining
    (chamberWallReduction standardIntertwining standardComposition standardReturn)
    (clearingReduction chamberClearing))

end Langlands.Stabilization.Local.WeightedPadic
