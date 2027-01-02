import Langlands.Stabilization.Descent.DescentFoldCovers

/-! # Presenting both derived covers on the first pinned group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open Global GroupScheme TwistedElliptic DescentGeometry Endoscopy.Weighted Endoscopy.Nonstandard
open Nonstandard

namespace DescentInner

variable {F : Type} [Field F] {G B E : Pinned F}

/-- An isomorphism over the ground field realizing the rational map of
this very triple. The square on the tori is given before base change. -/
structure Identification (T : Triple G B) where
  iso : TorusPairIso G B
  torus : G.pin.torus ≅ B.pin.torus
  square : CommGroupScheme.groupHom torus.hom ≫ B.pin.inclusion = G.pin.inclusion ≫ iso.groupIso.hom
  rational : ∀ y, iso.push.baseChange ℤ ℚ _ _ y = T.j.push y
  coroot : ∀ i, iso.push (G.datum.datum.coroot (T.τ i)) = B.datum.datum.coroot i

/-- Pull the second covering map back along the identification, retaining
its target and the induced map on all signed indices. -/
def Identification.Pulls {T : Triple G B} (a : Identification T)
    (Y : DiagramDerivedCover B E) (Z : DiagramDerivedCover G E) : Prop :=
  Z.π = a.iso.groupIso.hom ≫ Y.π ∧ Z.e = Y.e.comp a.iso.push.toLinearMap ∧
  ∀ i, Z.index (T.τ i) = Y.index i

end DescentInner

open DescentInner

/-- Unit factors give an isomorphism of the two simply connected groups.
The transported diagram has the identity on rational cocharacters. -/
def DescentInnerCoversStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G B : Pinned F} (T : Triple G B),
    (∀ i, T.b i = 1) → ∃ (a : Identification T) (U : Triple G G),
      (∀ y, U.j.push y = y) ∧ (∀ i, U.τ i = i ∧ U.b i = 1) ∧
      (∀ V, GoodPlaces T V → GoodPlaces U V) ∧
      ∀ {E : Pinned F} (Y : DiagramDerivedCover B E), CoverIsogeny.Based Y →
        ∃ Z : DiagramDerivedCover G E, a.Pulls Y Z ∧ CoverIsogeny.Based Z ∧
          ∀ {L : QuasiSplitChart F} {S : EndoscopicTorus L} {H : Pinned F}
            (C : Fold.Diagram S H E) (X : DiagramDerivedCover G H),
            C.Square X Y T → C.Square X Z U

end Langlands.Stabilization.Descent
