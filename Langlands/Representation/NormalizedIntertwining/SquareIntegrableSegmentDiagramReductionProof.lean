import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramReduction
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramAssembly
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentRangeReductionProof

/-!
# Proof of the reduction of MW §I.8 (ii) for square-integrable blocks

`SquareIntegrableSegmentDiagramReductionStatement` from the assembly of the segment diagram out of
the range equality of step 2 (`squareIntegrableSegmentDiagram_of_range`) and the reduction of
step 2 (`squareIntegrableSegmentRangeReduction`).
-/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- MW §I.8 (ii) for square-integrable blocks from §I.1 (1), §I.1 (2), §I.6.3 (ii) and §I.2 (1). -/
theorem squareIntegrableSegmentDiagramReduction :
    SquareIntegrableSegmentDiagramReductionStatement.{uF, uV} :=
  fun hcoc htemp hUnl hL => squareIntegrableSegmentDiagram_of_range hcoc htemp
    (squareIntegrableSegmentRangeReduction hcoc htemp hUnl hL)

end Langlands.NormalizedIntertwining
