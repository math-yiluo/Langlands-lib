import Langlands.Representation.Hecke.HyperspecialCornerCommutativityReduction
import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanProof
import Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionProof

/-!
# Commutativity of the unramified Hecke algebra of a hyperspecial subgroup

The Cartan covering and the torus-inverting automorphism of the rational-point group give
commutativity by Gelfand's argument.
-/

universe u

namespace Langlands.Hecke

/-- Getz–Hahn, Theorem 5.5.2. The Hecke corner of a hyperspecial subgroup is commutative
for every Haar measure. -/
theorem hyperspecialCornerCommutativity : HyperspecialCornerCommutativityStatement.{u} :=
  hyperspecialCornerCommutativity_of_cartan_of_torusInversion
    BruhatTits.Cartan.hyperspecialModelTorusCartan
    GroupScheme.IntegralModel.hyperspecialTorusInversion

end Langlands.Hecke
