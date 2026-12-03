import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityReduction
import Langlands.Representation.Hecke.HyperspecialCornerCommutativityProof

/-!
# Commutativity of the Hecke corners of an integral family

The adelic reduction applies hyperspecial corner commutativity to the completed integral
model at almost every finite place.
-/

universe uF

namespace Langlands.Hecke

/-- At almost every finite place, the Hecke corner of a compact open subgroup from an
integral family is commutative for the given Haar measure. -/
theorem integralFamilyCornerCommutativity : IntegralFamilyCornerCommutativityStatement.{uF} :=
  IntegralFamilyCorner.integralFamilyCornerCommutativity_of_hyperspecial
    hyperspecialCornerCommutativity

end Langlands.Hecke
