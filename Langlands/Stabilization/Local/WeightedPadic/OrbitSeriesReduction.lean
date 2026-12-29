import Langlands.Stabilization.Local.WeightedPadic.OrbitSeries

/-! # Reduction of the virtual orbit series to rational character identities -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v r

/-- Pass from descent on individual induced representations and the
weighted character laws on the faces to Fourier inversion on a virtual orbit. -/
def OrbitSeriesReductionStatement : Prop :=
  RationalDescentStatement.{u,v,0,r} →
  RationalWeightedCharacterStatement.{u,0,0,r} →
  OrbitSeriesStatement.{u,v,r}

end Langlands.Stabilization.Local.WeightedPadic
