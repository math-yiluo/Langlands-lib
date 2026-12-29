import Langlands.Endoscopy.TwistedTransferFactor.CentralQuotient

/-! # The relative geometric cycle for the two central quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
  {U : InnerSection C} {L R : StableTorus C α}

namespace GeometricLift

/-- The ordered cochain in the product of the two preimage tori. -/
def paired (v : GaloisSide F → L.sc) (w : GaloisSide F → R.sc) :
    GaloisSide F → L.sc × R.sc := fun σ => ((v σ)⁻¹, w σ)

/-- The geometric representative before taking total cohomology. -/
def Represents (D : GeometricLift U L) (E : GeometricLift U R)
    (X : (GaloisSide F → (L.scPair R).Q) × (L.torusPair R).Q) : Prop :=
  ∃ (v : GaloisSide F → L.sc) (w : GaloisSide F → R.sc),
    (∀ σ, L.j (v σ) = D.cochain σ) ∧ (∀ σ, R.j (w σ) = E.cochain σ) ∧
    X = (L.scPair R).project (L.torusPair R) (paired v w) (D.t, E.t⁻¹)

end GeometricLift

/-- Existence, the hypercocycle equations and independence up to a boundary for
fixed twisted elements and fixed images in the two coinvariant tori. -/
def GeometricCycleStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {C : AlgebraicFundamentalGroup.Choice F G} {α : G ≅ G}
    {U : InnerSection C} {L R : StableTorus C α} (D : GeometricLift U L) (E : GeometricLift U R),
    (∃! X, D.Represents E X) ∧
    (∃! d : (L.scPair R).Differential (L.torusPair R), d.d = L.pairDiff R) ∧
    ∀ d : (L.scPair R).Differential (L.torusPair R), d.d = L.pairDiff R →
    ∀ X, D.Represents E X → d.complex.IsCycle X ∧
      ∀ (D' : GeometricLift U L) (E' : GeometricLift U R), D'.x = D.x → E'.x = E.x →
        L.Equivalent D.t D'.t → R.Equivalent E.t E'.t →
        ∀ X', D'.Represents E' X' → ∃ z, X' = X * d.complex.boundary z

end Langlands.Endoscopy.TwistedTransferFactor
