import Langlands.Stabilization.Local.WeightedPadic.RationalDescent

/-! # Reduction of rational descent to block regularity and central vanishing -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v w r

/-- The two single-Levi inputs suffice for descent, including all singular twists. -/
def RationalDescentReductionStatement : Prop :=
  BlockRegularityStatement.{u,v,r} → BlockRegularityStatement.{u,w,r} →
  CentralVanishingStatement.{u,v,r} → CentralVanishingStatement.{u,w,r} →
  RationalDescentStatement.{u,v,w,r}

#check RationalDescentReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
