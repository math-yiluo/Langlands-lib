import Langlands.Ngo.Support.CupCap
import Langlands.Ngo.Support.CupFreeness

/-! # Exterior freeness for integration along a smooth proper action -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u w

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- Under ample Chern power nonvanishing on the group, the cohomology
of a proper scheme with finite stabilizers is free over the exterior
algebra acting by the smooth trace of external products. -/
def ProperCapFreenessStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] [ConnectedSpace G.X.left]
    (d : ℕ) [SmoothOfRelativeDimension d (toPoint G.X).left]
    (t : CupTateIso ℓ G.X d (2 * d)), topologicalKrullDim G.X.left ≤ (d : WithBot ℕ∞) →
    (∃ M : LineBundle G.X.left, M.IsAmple) →
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (X : Over (Spec (.of K))) [IsProper X.hom] (a : SchemeAction G X),
      (∀ x : point K ⟶ X, IsFinite (Limits.pullback.snd (ActionStabilizer.stabProj a).left x.left)) →
    ∀ (_t : CupTwistIso ℓ X) (L : LineBundle X.left), L.IsAmple →
    ∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ X)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ X) = cupScalar ℓ X →
    ∀ (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (p : Z ⟶ G.X) (q : Z ⟶ X), IsPullback p q (toPoint G.X) (toPoint X) →
    let m := a.act p q
    let V := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p
    ∃ (sq : IsPullback p m (toPoint G.X) (toPoint X)) (_ : IsProper m.left)
      (_ : SmoothOfRelativeDimension d m.left)
      (r : V.obj (boundedConstructibleTateTwist ℓ G.X d (2 * d)) ≅
        boundedConstructibleTateTwist ℓ Z d (2 * d)),
      IsCupTraceComparison ℓ p m sq d r ∧
      ∃ J, IsCupIntegral ℓ m d (pullTraceShift (Functor.Monoidal.εIso V).symm r t) J ∧
        ∀ (W : Type w) [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
          (φ : W ≃ₗ[PadicAlgCl ℓ] compactGroup ℓ G.X (2 * d - 1)),
        let E := ExteriorAlgebra (PadicAlgCl ℓ) W
        let cap := fun (v : W) (x : cupRing ℓ X) =>
          J (cupPullback ℓ p (compactIncl ℓ G.X (2 * d - 1) (φ v)) * cupPullback ℓ q x)
        (∃ _m : Module E (cupRing ℓ X), IsScalarTower (PadicAlgCl ℓ) E (cupRing ℓ X) ∧
          ∀ v x, ExteriorAlgebra.ι (PadicAlgCl ℓ) v • x = cap v x) ∧
        ∀ [Module E (cupRing ℓ X)] [IsScalarTower (PadicAlgCl ℓ) E (cupRing ℓ X)],
          (∀ v x, ExteriorAlgebra.ι (PadicAlgCl ℓ) v • x = cap v x) →
          Module.Free E (cupRing ℓ X) ∧
          ∀ H, IsCupGrading ℓ X H → ∀ n x, x ∈ H n → ∀ v, cap v x ∈ H (n - 1)

end Langlands.Ngo.Support
