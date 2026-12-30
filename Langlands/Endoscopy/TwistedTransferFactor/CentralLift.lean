import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryExact

/-! # Central lifts for the auxiliary relative quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Centrality of geometric points is detected on the quotient of a z-extension.
The condition for the auxiliary relative quotient can thus be tested downstairs. -/
def CentralLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (z : ZExtension H),
    (∀ y : BarPoints z.H, y ∈ Subgroup.center (BarPoints z.H) ↔
      zProject z y ∈ Subgroup.center (BarPoints H)) ∧
    (∀ h ∈ Subgroup.center (BarPoints H), ∃ y ∈ Subgroup.center (BarPoints z.H),
      zProject z y = h) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} {C : AlgebraicFundamentalGroup.Choice F G}
      {α : G ≅ G} {L R : StableTorus C α} (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R),
    P.CompatibleCenters Q ↔ ∀ (t : L.points) (s : R.points), (t,s) ∈ (L.torusPair R).N →
      (t,s) ∈ centralAnti P.norm Q.norm

end Langlands.Endoscopy.TwistedTransferFactor
