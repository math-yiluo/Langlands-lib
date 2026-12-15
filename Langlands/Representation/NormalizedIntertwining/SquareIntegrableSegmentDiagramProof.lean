import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramReductionProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Mœglin–Waldspurger §I.8 (ii) for square-integrable blocks. -/
theorem squareIntegrableSegmentDiagram : SquareIntegrableSegmentDiagramStatement.{uF, uV} :=
  squareIntegrableSegmentDiagramReduction normalizedCocycle temperedHolomorphy unlinkedSpehPair
    (langlandsQuotientImage_of_temperedHolomorphy temperedHolomorphy)

end Langlands.NormalizedIntertwining
