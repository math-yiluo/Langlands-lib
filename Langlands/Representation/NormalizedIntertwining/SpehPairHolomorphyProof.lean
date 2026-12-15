import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.DiscretePairPolesProof
import Langlands.Representation.NormalizedIntertwining.SpehPairDominationHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehPairRankOneHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehPairIrreducibilityCriterionProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- For two unlinked Speh blocks over a p-adic field, the induced representation
is irreducible and the normalized intertwiners are holomorphic in both orders
(Mœglin–Waldspurger, §I.6.3 (ii)). -/
theorem unlinkedSpehPair : UnlinkedSpehPairStatement.{uF, uV} :=
  unlinkedSpehPairReduction discretePairPoles spehPairDominationHolomorphy
    spehPairRankOneHolomorphy SpehPairAssembly.spehPairIrreducibilityCriterion

end Langlands.NormalizedIntertwining
