import Langlands.Representation.NormalizedIntertwining.SpehPairDominationReduction
import Langlands.Representation.NormalizedIntertwining.SpehPairRankOneHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.DiscretePairPolesProof
import Langlands.Representation.NormalizedIntertwining.SpehBlockLeftSplitProof
import Langlands.Representation.NormalizedIntertwining.SpehBlockRightSplitProof
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehPairAdjointHolomorphyProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Holomorphy of the normalized intertwiner for two Speh blocks under either
domination inequality, Mœglin–Waldspurger §I.6.3 (i) over a p-adic field. -/
theorem spehPairDominationHolomorphy : SpehPairDominationHolomorphyStatement.{uF, uV} :=
  spehPairDominationHolomorphy_of spehPairRankOneHolomorphy discretePairPoles
    spehBlockLeftSplit spehBlockRightSplit spehDiscretePairHolomorphy spehPairAdjointHolomorphy

end Langlands.NormalizedIntertwining
