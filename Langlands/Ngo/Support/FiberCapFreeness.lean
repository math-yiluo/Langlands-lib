import Langlands.Ngo.Support.ProperCapFreeness
import Langlands.Ngo.Support.FiberHomology
import Langlands.Ngo.Support.CupAlgebra

/-! # The free action on compact supports of a projective fibre -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- The generator in degree `-1` acts through the smooth action trace on
compact cohomology. The exterior action is free under ample nonvanishing. -/
def FiberCapFreenessStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
    [GeometricallyConnected G.X.hom] (d : ℕ) [SmoothOfRelativeDimension d G.X.hom],
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (X : Over (Spec (.of K))) [IsProper X.hom] (a : SchemeAction G X),
      (∀ x : point K ⟶ X, IsFinite (Limits.pullback.snd (ActionStabilizer.stabProj a).left x.left)) →
    ∀ L : LineBundle X.left, L.IsAmple →
    ∀ (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (p : Z ⟶ G.X) (q : Z ⟶ X), IsPullback p q (toPoint G.X) (toPoint X) →
    let W := (fiberHomology ℓ G.X d 1 : Type _)
    let E := ExteriorAlgebra (PadicAlgCl ℓ) W
    let m := a.act p q
    let V := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p
    let H := fun i => (compactGroup ℓ X i : Type _)
    ∃ (t : CupTateIso ℓ G.X d (2 * d)) (e : compactGroup ℓ G.X (2 * d - 1) ≃ₗ[PadicAlgCl ℓ] W),
      IsFiberHomologyEquiv ℓ G.X d t 1 e ∧
      ∃ (_ : SmoothOfRelativeDimension d (toPoint G.X).left)
        (sq : IsPullback p m (toPoint G.X) (toPoint X)) (_ : IsProper m.left)
        (_ : SmoothOfRelativeDimension d m.left)
        (r : V.obj (boundedConstructibleTateTwist ℓ G.X d (2 * d)) ≅
          boundedConstructibleTateTwist ℓ Z d (2 * d)),
        IsCupTraceComparison ℓ p m sq d r ∧
        ∃ J, IsCupIntegral ℓ m d (pullTraceShift (Functor.Monoidal.εIso V).symm r t) J ∧
          ∃ _m : Module E (compactTotal ℓ X), IsScalarTower (PadicAlgCl ℓ) E (compactTotal ℓ X) ∧
            Module.Free E (compactTotal ℓ X) ∧
            (∀ v x, properTotalEquiv ℓ X (ExteriorAlgebra.ι (PadicAlgCl ℓ) v • x) =
              J (cupPullback ℓ p (compactIncl ℓ G.X (2 * d - 1) (e.symm v)) *
                cupPullback ℓ q (properTotalEquiv ℓ X x))) ∧
            ∀ (n : ℤ) (x : H n) (v : W), ∃ y : H (n - 1),
              ExteriorAlgebra.ι (PadicAlgCl ℓ) v • DirectSum.of H n x = DirectSum.of H (n - 1) y

end Langlands.Ngo.Support
