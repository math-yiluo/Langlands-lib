import Langlands.Endoscopy.SimultaneousTransfer.PreservedEnclosingTorus

/-! # The full twisted centralizer as a fixed subgroup of a maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer RegularModel
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G}

/-- The restriction of the twisted adjoint action to the enclosing torus. -/
def RestrictsAdjoint (E : PreservedEnclosingTorus α p) (β : E.T.toGrp ≅ E.T.toGrp) : Prop :=
  β.hom ≫ E.t = E.t ≫ (adjointAt α p).hom

/-- A preserved enclosing torus exists. For each such torus the restricted action
and the realization of the full centralizer as its fixed subgroup are unique. -/
def FixedCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G} {p : rationalPoints G} (m : RegularModel α p), IsConnectedReductive G →
    Nonempty (PreservedEnclosingTorus α p) ∧
    ∀ E : PreservedEnclosingTorus α p, (∃! β, RestrictsAdjoint E β) ∧
    ∀ β, RestrictsAdjoint E β →
      ∃! f : m.Z ⟶ E.T.toGrp, f ≫ E.t = m.i ∧
        (endomorphismFixedSubgroup β.hom).IsRepresentedBy f

end Langlands.Endoscopy.TwistedTransferFactor
