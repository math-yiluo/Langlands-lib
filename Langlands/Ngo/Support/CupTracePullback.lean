import Langlands.Ngo.Support.CupIntegral

/-! # Pullback of trace integrals on products -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- Integration in a product, normalized by trace exchange from the first factor.
The second projection can in particular be the action in action coordinates. -/
def IsProductIntegral (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {X Y Z : Over (Spec (.of K))} [IsProper X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ X) (q : Z ⟶ Y) (d : ℕ) (t : CupTateIso ℓ X d (2 * d))
    (I : cupRing ℓ Z →+ cupRing ℓ Y) : Prop :=
  let V := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p
  ∃ (_ : SmoothOfRelativeDimension d (toPoint X).left)
    (sq : IsPullback p q (toPoint X) (toPoint Y)) (_ : IsProper q.left)
    (_ : SmoothOfRelativeDimension d q.left)
    (r : V.obj (boundedConstructibleTateTwist ℓ X d (2 * d)) ≅
      boundedConstructibleTateTwist ℓ Z d (2 * d)),
    IsCupTraceComparison ℓ p q sq d r ∧
      IsCupIntegral ℓ q d (pullTraceShift (Functor.Monoidal.εIso V).symm r t) I

/-- A map of products over the first factor commutes with normalized
integration. The extra class on the new base stays on the right. -/
def CupTracePullbackStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [IsProper X.hom] (d : ℕ) (t : CupTateIso ℓ X d (2 * d))
    (Y Z : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ X) (q : Z ⟶ Y) (I : cupRing ℓ Z →+ cupRing ℓ Y),
    IsProductIntegral ℓ p q d t I →
    ∀ (B C : Over (Spec (.of K))) [LocallyOfFiniteType B.hom] [QuasiCompact B.hom]
      [IsSeparated B.hom] [LocallyOfFiniteType C.hom] [QuasiCompact C.hom] [IsSeparated C.hom]
      (u : C ⟶ X) (v : C ⟶ B) (J : cupRing ℓ C →+ cupRing ℓ B),
      IsProductIntegral ℓ u v d t J → ∀ (f : B ⟶ Y) (g : C ⟶ Z),
      g ≫ p = u → g ≫ q = v ≫ f → ∀ x y,
        J (cupPullback ℓ g x * cupPullback ℓ v y) = cupPullback ℓ f (I x) * y

end Langlands.Ngo.Support
