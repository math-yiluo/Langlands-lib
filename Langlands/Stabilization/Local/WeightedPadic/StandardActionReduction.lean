import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws
import Langlands.Stabilization.Local.WeightedPadic.TwistedRadicalQuotient

/-! # The measure input to fixed-level equivariance -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v r

/-- Equivariance of continued standard operators on full fixed spaces follows
from the twisted change of variables on the left quotient of radicals. -/
def StandardActionReductionStatement : Prop :=
  TwistedRadicalQuotientStatement → StandardActionStatement.{u,v,r}

#check StandardActionReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
