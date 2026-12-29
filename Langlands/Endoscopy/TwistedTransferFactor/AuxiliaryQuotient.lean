import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryTorus
import Langlands.Endoscopy.TwistedTransferFactor.CentralQuotient

/-! # The relative quotient of the two pullbacks and its differential -/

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

namespace AuxiliaryTorus
variable (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R)

abbrev basePair := P.base.prodMap Q.base
abbrev pairDiff := P.diff.prodMap Q.diff

/-- The relation on pullback pairs requires opposite central images in both
ambient groups. -/
def pair : StableQuotient (GaloisSide F) (P.points × Q.points) where
  N := ((L.torusPair R).N.comap (P.basePair Q)) ⊓ centralAnti P.up Q.up
  stable σ x hx := by
    refine ⟨(L.torusPair R).stable σ (P.basePair Q x) hx.1, ?_⟩
    exact (centralPair (GaloisSide F) P.up Q.up
      (fun τ a => bar_map_smul P.j τ a.val.2)
      (fun τ b => bar_map_smul Q.j τ b.val.2)).stable σ x hx.2

/-- Forget the auxiliary coordinates on both sides. -/
def forget : (P.pair Q).Q →* (L.torusPair R).Q :=
  QuotientGroup.map (P.pair Q).N (L.torusPair R).N (P.basePair Q) (fun _ hx => hx.1)

end AuxiliaryTorus

/-- The two maps to the auxiliary quotient descend. Forgetting the extra
coordinates commutes with Galois and recovers the original differential. -/
def AuxiliaryQuotientStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
    {z : ZExtension H} {L R : StableTorus C α} (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R),
    Function.Surjective (P.forget Q) ∧
    (∀ σ x, P.forget Q ((P.pair Q).action σ x) = (L.torusPair R).action σ (P.forget Q x)) ∧
    (∃! l : (L.torusPair R).Differential (P.pair Q), l.d = P.oneSub.prodMap Q.oneSub) ∧
    (∃! d : (L.scPair R).Differential (P.pair Q), d.d = P.pairDiff Q) ∧
    ∀ d : (L.scPair R).Differential (P.pair Q), d.d = P.pairDiff Q →
    ∀ e : (L.scPair R).Differential (L.torusPair R), e.d = L.pairDiff R →
      (P.forget Q).comp d.complex.d = e.complex.d

end Langlands.Endoscopy.TwistedTransferFactor
