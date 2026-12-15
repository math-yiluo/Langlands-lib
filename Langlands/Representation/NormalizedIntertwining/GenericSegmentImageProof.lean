import Langlands.Representation.NormalizedIntertwining.GenericSegmentImageReductionProof
import Langlands.Representation.NormalizedIntertwining.SegmentHeadProductIrreducibleProof
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPointProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramReductionProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The image of the segment reversal for a generic unitary block (MW §I.11). -/
theorem genericSegmentImage : GenericSegmentImageStatement.{uF, uV} :=
  genericSegmentImageReduction
    (squareIntegrableSegmentDiagramReduction normalizedCocycle temperedHolomorphy
      unlinkedSpehPair langlandsQuotientImage)
    segmentHeadProductIrreducible temperedHolomorphy langlandsQuotientImage
    refinedIntertwiningAtPoint

end Langlands.NormalizedIntertwining
