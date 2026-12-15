import Langlands.Representation.NormalizedIntertwining.SpehBlockProofAssembly
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramReductionProof
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Holomorphy and nonvanishing for p-adic Speh blocks (Mœglin–Waldspurger, Proposition I.10). -/
theorem spehBlockHolomorphy :
    SpehBlockHolomorphyStatement.{uF, uV} :=
  spehBlockHolomorphy_of_squareIntegrableSegmentDiagram langlandsQuotientImage
    (squareIntegrableSegmentDiagramReduction normalizedCocycle temperedHolomorphy
      unlinkedSpehPair langlandsQuotientImage)

end Langlands.NormalizedIntertwining
