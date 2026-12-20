import Langlands.Ngo.Support.CupIntegral
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Integration along the action of a smooth proper group -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.GroupScheme

universe u v

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- In coordinates given by the first projection and the action, integrate
an external product by pairing with the inverse pullback of each group
factor in an expansion of the action pullback. -/
def CupCapStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (d : ℕ)
    [SmoothOfRelativeDimension d (toPoint G.X).left] (t : CupTateIso ℓ G.X d (2 * d))
    (X Z : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G.X) (q : Z ⟶ X), IsPullback p q (toPoint G.X) (toPoint X) →
    ∀ a : SchemeAction G X,
    let m := a.act p q
    let V := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p
    ∃ (sq : IsPullback p m (toPoint G.X) (toPoint X)) (_ : IsProper m.left)
      (_ : SmoothOfRelativeDimension d m.left)
      (r : V.obj (boundedConstructibleTateTwist ℓ G.X d (2 * d)) ≅
        boundedConstructibleTateTwist ℓ Z d (2 * d)),
      IsCupTraceComparison ℓ p m sq d r ∧
      ∃ J, IsCupIntegral ℓ m d (pullTraceShift (Functor.Monoidal.εIso V).symm r t) J ∧
        ∀ (I : Type v) [Fintype I] (B : I → cupRing ℓ G.X) (D : I → cupRing ℓ X)
          (x : cupRing ℓ X), cupPullback ℓ m x = ∑ i, cupPullback ℓ p (B i) * cupPullback ℓ q (D i) →
        ∀ w, J (cupPullback ℓ p w * cupPullback ℓ q x) =
          ∑ i, cupScalar ℓ X (cupTrace ℓ G.X d t (w * cupPullback ℓ (𝟙 G.X)⁻¹ (B i))) * D i

end Langlands.Ngo.Support
