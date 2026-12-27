import Langlands.Ngo.Support.ProperEvaluation

/-! # Restricting the parameters of a geometric action -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 600000

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Over a fixed proper family, restriction of a geometric action to
another parameter scheme yields the pullback action. For smooth parameters
the integrated action restricts by the covariant map on homology. -/
def ActionRestrictionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G G' X Z Z' : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType G'.hom] [QuasiCompact G'.hom] [IsSeparated G'.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
    (p : Z ⟶ G) (q m : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S) [IsProper f.left]
    (p' : Z' ⟶ G') (q' m' : Z' ⟶ X) (g' : G' ⟶ S)
    (sq : IsPullback p q g f) (sa : IsPullback p m g f)
    (sq' : IsPullback p' q' g' f) (sa' : IsPullback p' m' g' f)
    (h : G' ⟶ G) (w : h ≫ g = g') (v : Z' ⟶ Z),
    v ≫ p = p' ≫ h → v ≫ q = q' → v ≫ m = m' →
    let R := Profinite.padicAlgClRingObj ℓ
    let A := relativeCompact ℓ f
    let W := (boundedConstructibleUpperStar R ℓ g).obj A
    let W' := (boundedConstructibleUpperStar R ℓ g').obj A
    ∀ (a : W ⟶ W) (a' : W' ⟶ W'),
      IsGeometricAction ℓ sq sa a → IsGeometricAction ℓ sq' sa' a' →
        a' ≫ (actionTriangle ℓ w A).hom =
          (actionTriangle ℓ w A).hom ≫ (boundedConstructibleUpperStar R ℓ h).map a ∧
        ∀ (d e : ℕ) [SmoothOfRelativeDimension d g.left] [SmoothOfRelativeDimension e g'.left],
          ∃ l, IsHomologyPush ℓ w e d l ∧
            actionIntegral ℓ g' e a' = l ▷ A ≫ actionIntegral ℓ g d a

end Langlands.Ngo.Support
