import Langlands.Representation.NormalizedIntertwining.GenericSegmentDiagramInputsProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramReductionProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The intertwining diagram for segments of generic unitary blocks (MW §I.11). -/
theorem genericSegmentDiagram : GenericSegmentDiagramStatement.{uF, uV} :=
  genericSegmentDiagram_of_squareIntegrable normalizedCocycle temperedHolomorphy
    (squareIntegrableSegmentDiagramReduction normalizedCocycle temperedHolomorphy
      unlinkedSpehPair langlandsQuotientImage)

end Langlands.NormalizedIntertwining
