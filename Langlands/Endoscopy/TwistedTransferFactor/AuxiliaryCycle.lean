import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryQuotient
import Langlands.Endoscopy.TwistedTransferFactor.GeometricCycle

/-! # The geometric representative with a z-pair -/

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
  {z : ZExtension H} {L R : StableTorus C α} {U : InnerSection C}

namespace AuxiliaryTorus
variable (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R)

/-- Both pullback points are prescribed by their coordinates. -/
def Represents (D : GeometricLift U L) (E : GeometricLift U R) (p q : rationalPoints z.H)
    (X : (GaloisSide F → (L.scPair R).Q) × (P.pair Q).Q) : Prop :=
  ∃ (x : P.points) (y : Q.points) (v : GaloisSide F → L.sc) (w : GaloisSide F → R.sc),
    P.base x = D.t ∧ P.up x = barPoint p ∧ Q.base y = E.t ∧ Q.up y = barPoint q ∧
    (∀ σ, L.j (v σ) = D.cochain σ) ∧ (∀ σ, R.j (w σ) = E.cochain σ) ∧
    X = (L.scPair R).project (P.pair Q) (GeometricLift.paired v w) (x, y⁻¹)

end AuxiliaryTorus

/-- Geometric cycle, comparison under forgetting, and independence for fixed
rational elements of the z-extension and fixed underlying twisted elements. -/
def AuxiliaryCycleStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G} {U : InnerSection C}
    {z : ZExtension H} {L R : StableTorus C α} (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R)
    (D : GeometricLift U L) (E : GeometricLift U R) (p q : rationalPoints z.H),
    P.norm D.t = zProject z (barPoint p) → Q.norm E.t = zProject z (barPoint q) →
    (∃! X, P.Represents Q D E p q X) ∧
    (∃! d : (L.scPair R).Differential (P.pair Q), d.d = P.pairDiff Q) ∧
    ∀ d : (L.scPair R).Differential (P.pair Q), d.d = P.pairDiff Q →
    ∀ X, P.Represents Q D E p q X → d.complex.IsCycle X ∧
      D.Represents E (X.1, P.forget Q X.2) ∧
      ∀ (D' : GeometricLift U L) (E' : GeometricLift U R), D'.x = D.x → E'.x = E.x →
        ∀ X', P.Represents Q D' E' p q X' → ∃ a, X' = X * d.complex.boundary a

end Langlands.Endoscopy.TwistedTransferFactor
