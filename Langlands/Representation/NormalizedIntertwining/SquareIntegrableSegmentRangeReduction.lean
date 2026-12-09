import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentRange
import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphy
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage

/-!
# Step 2 of MW §I.8 (ii) for square-integrable blocks from four results of MW §I

The implication from the cocycle relation of the normalized intertwining operators (MW §I.1 (1)),
their holomorphy on tempered blocks (MW §I.1 (2)), holomorphy for two unlinked Speh blocks
(MW §I.6.3 (ii)) and the Langlands quotient as the image of the longest normalized operator
(MW §I.2 (1)) to the range equality of step 2 of the proof of Lemma I.8 (ii) for
square-integrable blocks.
-/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- `NormalizedCocycleStatement`, `TemperedHolomorphyStatement`, `UnlinkedSpehPairStatement` and
`LanglandsQuotientImageStatement` imply `SquareIntegrableSegmentRangeStatement`. -/
def SquareIntegrableSegmentRangeReductionStatement : Prop :=
  NormalizedCocycleStatement.{uF, uV} → TemperedHolomorphyStatement.{uF, uV} →
    UnlinkedSpehPairStatement.{uF, uV} → LanglandsQuotientImageStatement.{uF, uV} →
      SquareIntegrableSegmentRangeStatement.{uF, uV}

end Langlands.NormalizedIntertwining
