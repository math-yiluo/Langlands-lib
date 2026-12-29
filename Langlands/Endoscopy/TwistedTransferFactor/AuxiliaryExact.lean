import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryQuotient

/-! # Exactness of the auxiliary relative quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
  {z : ZExtension H} {L R : StableTorus C α}

abbrev zIncl (z : ZExtension H) : BarPoints z.Z.toGrp →* BarPoints z.H :=
  affinePointsTarget _ z.i (CommAlgCat.of F (AlgebraicClosure F))

namespace AuxiliaryTorus
variable (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R)

/-- Opposite central elements have opposite norm images, with central lifts. -/
def CompatibleCenters : Prop :=
  ∀ (t : L.points) (s : R.points), (t,s) ∈ (L.torusPair R).N →
    Q.norm s = (P.norm t)⁻¹ ∧
    ∀ y : BarPoints z.H, zProject z y = P.norm t → y ∈ Subgroup.center (BarPoints z.H)

/-- Put a central element of the kernel of the z-extension on either side. -/
def Inserts (j : BarPoints z.Z.toGrp →* (P.pair Q).Q) : Prop :=
  ∀ c : BarPoints z.Z.toGrp,
    (∃ x, P.base x = 1 ∧ P.up x = zIncl z c ∧ j c = (P.pair Q).proj (x,1)) ∧
    (∃ y, Q.base y = 1 ∧ Q.up y = zIncl z c ∧ j c = (P.pair Q).proj (1,y))

end AuxiliaryTorus

/-- Insertion identifies the kernel of the forgetful map precisely under the
compatibility condition on centers. -/
def AuxiliaryExactStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
    {z : ZExtension H} {L R : StableTorus C α} (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R),
    Function.Surjective (P.forget Q) ∧
    (∃! j, P.Inserts Q j) ∧
    ∀ j, P.Inserts Q j → Function.Injective j ∧
      (∀ σ : GaloisSide F, ∀ c, j (σ • c) = (P.pair Q).action σ (j c)) ∧
      j.range ≤ (P.forget Q).ker ∧
      (j.range = (P.forget Q).ker ↔ P.CompatibleCenters Q)

end Langlands.Endoscopy.TwistedTransferFactor
