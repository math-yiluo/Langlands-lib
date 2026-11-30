import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticLeviEnlargementProof
import Langlands.GroupScheme.Rational.TypeE6StandardLeviComplementProof
import Langlands.GroupScheme.Rational.SimplyConnectedTensorProof
import Langlands.GroupScheme.Rational.TypeA2PowerWeilProductProof
import Langlands.GroupScheme.Rational.TypeA2PowerCenterCubeProof

/-! # The central `A₂` product for `E₆` Levi subgroups on quadratic covers

Platonov–Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 383–384:
for the Levi subgroup `C₁` of a parabolic subgroup of type `Π ∖ {α₂, α₄}` in a simply
connected group of type `E₆`, the subgroups `H = [C₁, C₁]` (type `A₂ × A₂`) and the type `A₂`
complement `B` generate `D = H B ⊇ C₁`, and `H × B → D` is a central isogeny.

The theorem `numberFieldTypeE6QuadraticLeviCentralProduct` proves
`NumberFieldTypeE6QuadraticLeviCentralProductStatement` in every universe by applying
`numberFieldTypeE6QuadraticLeviCentralProduct_of_reduction` to the proofs of its five inputs:
the Levi enlargement `numberFieldTypeE6QuadraticLeviEnlargement`, the standard Levi complement
`typeE6StandardLeviComplement`, and the three statements on simply connected groups of absolute
type `A₂^J`: `simplyConnectedTensor`, `simplyConnectedTypeA2PowerWeilProduct` and
`simplyConnectedTypeA2PowerCenterCube`.
-/

universe u

namespace Langlands.GroupScheme

/-- Platonov–Rapinchuk §6.8, printed pp. 383–384: under the hypotheses of
`NumberFieldTypeE6QuadraticLeviCentralProductStatement`, the Levi subgroup `t : C ⟶ G` factors
through a group `D` over `F` that receives a central isogeny, with kernel points of cube one,
from a finite product of Weil restrictions of simply connected absolutely almost-simple groups
of type `A₂`. -/
theorem numberFieldTypeE6QuadraticLeviCentralProduct :
    NumberFieldTypeE6QuadraticLeviCentralProductStatement.{u} :=
  numberFieldTypeE6QuadraticLeviCentralProduct_of_reduction
    numberFieldTypeE6QuadraticLeviEnlargement typeE6StandardLeviComplement simplyConnectedTensor
    simplyConnectedTypeA2PowerWeilProduct simplyConnectedTypeA2PowerCenterCube

end Langlands.GroupScheme
