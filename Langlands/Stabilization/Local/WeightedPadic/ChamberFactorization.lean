import Langlands.Stabilization.Local.WeightedPadic.BlockAssembly
import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws

/-! # Generic factorization through an adjacent twisted parabolic -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v r

/-- Generic reduced compositions suffice for wall identities on all of the
simultaneously regular set, even at exceptional points of the edge fractions. -/
def ChamberWallReductionStatement : Prop :=
  StandardIntertwiningStatement.{u,v,0,0,0} → StandardCompositionStatement.{u,v,r} →
    StandardReturnStatement.{u,v,r} → ChamberWallStatement.{u,v,r}

#check ChamberWallReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
