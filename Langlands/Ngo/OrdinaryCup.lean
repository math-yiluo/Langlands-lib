import Langlands.Ngo.OrdinaryMass
import Langlands.Ngo.Counting.OrbitCupChange

/-! # Ordinary endoscopic parameters in the separable closure of the local field -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.algebra OrdinaryPair.field OrdinaryPair.valuation OrdinaryPair.topology
  OrdinaryPair.localField fieldL algebraL galoisL closedL

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})

/-- Equality on cocharacters coming from a common finite Galois splitting field,
with its two embeddings related by `e`. -/
def InClosure (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F)
    (ξ : fixedDual (torusAction P.F P.s.L P.J.group))
    (ξ' : fixedDual (torusAction P.F (SeparableClosure P.F) P.J.group)) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra P.F E) (_ : Algebra E P.s.L)
    (_ : Algebra E (SeparableClosure P.F)) (_ : IsScalarTower P.F E P.s.L)
    (_ : IsScalarTower P.F E (SeparableClosure P.F)) (_ : FiniteDimensional P.F E) (_ : IsGalois P.F E),
    IsSplitTorus (baseChanged P.F E P.J.group).toGrp ∧
    (∀ x, e (algebraMap E P.s.L x) = algebraMap E (SeparableClosure P.F) x) ∧
    SameFiniteParameter P.F E P.s.L (SeparableClosure P.F) P.J.group ξ ξ'

/-- The endoscopic parameter at a transferred cameral lift, expressed in the closure
used to form the completed unramified extension. -/
def IsCompletedParameter (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F)
    (ξ' : fixedDual (torusAction P.F (SeparableClosure P.F) P.J.group)) : Prop :=
  ∃ ξ, P.IsParameter ξ ∧ P.InClosure e ξ ξ'

end OrdinaryPair

/-- Transport exists for each fixed point. The transferred parameters and the
ordinary endoscopic characters correspond under the evaluation cup. -/
def OrdinaryCupStatement : Prop :=
  ∀ (P : OrdinaryPair.{u,i,y}) (e : P.s.L ≃ₐ[P.F] SeparableClosure P.F)
    (r : TorusH1 P.F P.s.L P.J.group ≃* TorusH1 P.F (SeparableClosure P.F) P.J.group),
    CarriesOrbitCocycles e P.J.group r →
    (∀ ξ, ∃ ξ', P.InClosure e ξ ξ') ∧
    (∀ χ, P.HasCharacter χ ↔ ∃ ξ', P.IsCompletedParameter e ξ' ∧
      IsTransportedParameter P.F P.s.L P.J.group r χ ξ') ∧
    ∀ ξ', P.IsCompletedParameter e ξ' → ∃ χ, IsTransportedParameter P.F P.s.L P.J.group r χ ξ'

end Langlands.Ngo
