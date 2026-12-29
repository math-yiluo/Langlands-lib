import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryCycle
import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryExact
import Langlands.Endoscopy.TwistedTransferFactor.SourcePairing

/-! # Kernel translations of the relative geometric cycle -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor SourceTorus
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- Translation by a rational point of the kernel of the z-extension. -/
def zTranslate {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (z : ZExtension H) (c : rationalPoints z.Z.toGrp) (p : rationalPoints z.H) :=
  rationalPoints.map z.i c * p

/-- The two kernel translations act through their quotient under the map
of complexes induced by central insertion. -/
def AuxiliaryTranslationStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G} {U : InnerSection C}
    {z : ZExtension H} {L R : StableTorus C α} (P : AuxiliaryTorus z L) (Q : AuxiliaryTorus z R)
    (d : (L.scPair R).Differential (P.pair Q)), d.d = P.pairDiff Q →
    (∃ f : (torusPointsComplex z.Z).Map d.complex, P.Inserts Q f.f₁) ∧
    ∀ f : (torusPointsComplex z.Z).Map d.complex, P.Inserts Q f.f₁ →
    ∀ (D : GeometricLift U L) (E : GeometricLift U R) (p q : rationalPoints z.H) X,
      P.Represents Q D E p q X → ∀ c b : rationalPoints z.Z.toGrp,
        let Y := f.push (1, barPoint (c / b))
        d.complex.IsCycle Y ∧ d.complex.IsCycle (X * Y) ∧
        P.Represents Q D E (zTranslate z c p) (zTranslate z b q) (X * Y) ∧
        ∀ X', P.Represents Q D E (zTranslate z c p) (zTranslate z b q) X' → X' = X * Y

end Langlands.Endoscopy.TwistedTransferFactor
