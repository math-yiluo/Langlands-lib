import Langlands.Stabilization.Local.WeightedPadic.RationalApplication

/-! # Reduction of the rational weighted character map to local spectral results -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u r

/-- Construct the map on the actual orbital quotient from the chamber, trace
and localization results. The Euclidean existence clause and the clause for
all compatible chambers use different universes for the chamber space. -/
def RationalApplicationReductionStatement : Prop :=
  RationalChambersStatement.{0,0} →
  DescentGeometryStatement.{u,0,0} →
  CentralVanishingStatement.{u,0,0} →
  RationalWeightedCharacterStatement.{u,0,0,0} →
  RationalModelStatement.{u,0,0} →
  CentralVanishingStatement.{u,0,r} →
  RationalWeightedCharacterStatement.{u,0,0,r} →
  RationalModelStatement.{u,0,r} →
  RationalPhiStatement.{u,0,0,0,0,0} →
  SpectrumComparisonStatement.{u} →
  RationalApplicationStatement.{u,r}

#check RationalApplicationReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
