import Langlands.Stabilization.Local.WeightedPadic.VirtualWeighted
import Langlands.Stabilization.Local.WeightedPadic.BlockComparison

/-! # Descent to virtual tempered characters from existence of the finite blocks -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v r

/-- The block existence hypothesis suffices for the factorization of any
weighted family and for its uniform level bound. -/
def VirtualWeightedFromBlocksStatement : Prop :=
  BlockExistenceStatement.{u,v,r} → VirtualWeightedStatement.{u,v,r}

#check VirtualWeightedFromBlocksStatement

end Langlands.Stabilization.Local.WeightedPadic
