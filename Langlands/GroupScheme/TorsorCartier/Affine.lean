import Langlands.GroupScheme.TorsorCartierPatch

/-! # Patching affine flat schemes along a span -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.FppfTorsor.Cartier

/-- An affine flat scheme on each piece with an identification on the overlap is
induced from an affine flat scheme on the base. -/
def AffineObjects {S : Scheme.{u}} {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D) : Prop :=
  ∀ (P : Over U.left) (Q : Over D.left) (W : Over K.left)
    (a : W.left ⟶ P.left) (b : W.left ⟶ Q.left),
    IsAffineHom P.hom → Flat P.hom → IsAffineHom Q.hom → Flat Q.hom →
    IsPullback a W.hom P.hom i.left → IsPullback b W.hom Q.hom j.left →
    ∃ (X : Over S) (p : P.left ⟶ X.left) (q : Q.left ⟶ X.left),
      IsAffineHom X.hom ∧ Flat X.hom ∧ IsPullback p P.hom X.hom U.hom ∧
        IsPullback q Q.hom X.hom D.hom ∧ a ≫ p = b ≫ q

/-- Maps from an affine flat scheme to an affine scheme are determined uniquely
by compatible maps from the two restrictions to the target. -/
def AffineArrows {S : Scheme.{u}} {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D) : Prop :=
  ∀ (X Y : Over S) (P : Over U.left) (Q : Over D.left) (W : Over K.left)
    (a : W.left ⟶ P.left) (b : W.left ⟶ Q.left) (p : P.left ⟶ X.left) (q : Q.left ⟶ X.left),
    IsAffineHom X.hom → Flat X.hom → IsAffineHom Y.hom →
    IsPullback p P.hom X.hom U.hom → IsPullback q Q.hom X.hom D.hom →
    IsPullback a W.hom P.hom i.left → IsPullback b W.hom Q.hom j.left → a ≫ p = b ≫ q →
    ∀ (f : P.left ⟶ Y.left) (g : Q.left ⟶ Y.left),
      f ≫ Y.hom = P.hom ≫ U.hom → g ≫ Y.hom = Q.hom ≫ D.hom → a ≫ f = b ≫ g →
      ∃! h : X.left ⟶ Y.left, h ≫ Y.hom = X.hom ∧ p ≫ h = f ∧ q ≫ h = g

end Langlands.GroupScheme.FppfTorsor.Cartier
