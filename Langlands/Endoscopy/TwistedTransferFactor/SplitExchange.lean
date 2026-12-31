import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.Endoscopy.SplitTwist
import Langlands.GroupScheme.Products

/-! # Norm and full centralizer of an exchanged pair of group schemes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

namespace Exchange

/-- Exchange using the two directions of a single rational isomorphism. -/
def twist (τ : H ≅ G) : G ⊗ H ≅ G ⊗ H := (β_ G H) ≪≫ (τ ⊗ᵢ τ.symm)

/-- Ordered coordinates on the product over the ground field. -/
def pair (G H : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints (G ⊗ H) ≃* rationalPoints G × rationalPoints H :=
  productPointsEquiv G H (Over.mk (𝟙 _))

/-- First projection of the cyclic norm. -/
def norm (τ : H ≅ G) (p : rationalPoints (G ⊗ H)) : rationalPoints G :=
  splitTwist.norm (rationalPoints.mapEquiv τ) (pair G H p)

/-- The two maps exchanged by twisted conjugation at a rational point. -/
def left (τ : H ≅ G) (p : rationalPoints (G ⊗ H)) : H ≅ G :=
  τ ≪≫ G.innerIso (pair G H p).1

def right (τ : H ≅ G) (p : rationalPoints (G ⊗ H)) : G ≅ H :=
  τ.symm ≪≫ H.innerIso (pair G H p).2

end Exchange

open Exchange

/-- The norm controls the action on the first factor after two steps.
The centralizer scheme of the norm lifts to the graph of the second step. -/
def SplitExchangeStatement : Prop :=
  ∀ {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    (τ : H ≅ G) (p : rationalPoints (G ⊗ H)),
    let a := adjointAt (twist τ) p
    let b := adjointAt (Iso.refl G) (norm τ p)
    pair G H (rationalPoints.mapEquiv (twist τ) p) =
      splitTwist (rationalPoints.mapEquiv τ) (pair G H p) ∧
    a.hom ≫ fst G H = snd G H ≫ (left τ p).hom ∧
    a.hom ≫ snd G H = fst G H ≫ (right τ p).hom ∧
    (right τ p).hom ≫ (left τ p).hom = b.hom ∧
    ∀ {Z : GroupScheme (Spec (CommRingCat.of F))} (i : Z ⟶ G),
      (endomorphismFixedSubgroup b.hom).IsRepresentedBy i →
        (endomorphismFixedSubgroup a.hom).IsRepresentedBy
          (lift i (i ≫ (right τ p).hom))

end Langlands.Endoscopy.TwistedTransferFactor
