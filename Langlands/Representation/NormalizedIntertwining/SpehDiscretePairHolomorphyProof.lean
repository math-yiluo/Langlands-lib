import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairReductionProof
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairSimplePoleProof
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidue

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Mœglin–Waldspurger, Lemma I.6.2 (i), for a Speh block and a square-integrable
block over a p-adic field. -/
theorem spehDiscretePairHolomorphy : SpehDiscretePairHolomorphyStatement.{uF, uV} :=
  spehDiscretePairReduction spehDiscretePairSimplePole spehDiscretePairResidue

end Langlands.NormalizedIntertwining
