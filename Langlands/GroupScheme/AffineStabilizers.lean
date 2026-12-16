import Langlands.GroupScheme.SchemeActionStabilizer
import Langlands.GroupScheme.Lie.VectorBaseChange

/-! # Geometric stabilizers of actions on schemes -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.GroupScheme

open ActionStabilizer

/-- The scheme-theoretic stabilizer over every geometric point of the
space acted upon is affine. -/
def SchemeAction.HasAffineStabilizers {S : Scheme.{u}} {G : GroupScheme S} {X : Over S}
    (a : SchemeAction G X) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ X.left),
    IsAffine (pullback (stabProj a).left x)

/-- Stabilizers commute with arbitrary base change. In particular, affineness
of all geometric stabilizers is preserved. -/
def AffineStabilizersStatement : Prop :=
  ∀ (S : Scheme.{u}) (G : GroupScheme S) (X : Over S) (a : SchemeAction G X)
    (T : Scheme.{u}) (b : T ⟶ S),
    (∃ e : (Over.pullback b).obj (stab a) ≅ stab (Lie.pullAction b a),
      e.hom ≫ stabProj (Lie.pullAction b a) = (Over.pullback b).map (stabProj a)) ∧
    (∀ (Y : Scheme.{u}) (x : Y ⟶ ((Over.pullback b).obj X).left),
      ∃ i : pullback (stabProj (Lie.pullAction b a)).left x ≅
          pullback (stabProj a).left (x ≫ pullback.fst X.hom b),
        i.hom ≫ pullback.snd _ _ = pullback.snd _ _) ∧
    (a.HasAffineStabilizers → (Lie.pullAction b a).HasAffineStabilizers)

end Langlands.GroupScheme
