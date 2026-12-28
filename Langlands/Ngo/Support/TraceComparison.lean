import Langlands.Ngo.Support.ActionBaseChange
import Langlands.Ngo.Support.PointCapTransport
import Langlands.Ngo.Support.GeometricCaps

/-! # The normalized action trace on the fibre of a proper family -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Ngo.Counting Langlands.Geometry.Perverse Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- When the fibre action restricts along a parameter map to an action
of a proper smooth group, the iterated pullback of the family cap realizes
the normalized trace for that action. -/
def TraceComparisonStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (S P X Z : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ P) (q m : Z ⟶ X) (g : P ⟶ S) (f : X ⟶ S) [IsProper f.left]
    (sq : IsPullback p q g f) (sa : IsPullback p m g f)
    (d : ℕ) [SmoothOfRelativeDimension d g.left]
    (r : point K ⟶ S) (P₀ M : Over (Spec (.of K)))
    [LocallyOfFiniteType P₀.hom] [QuasiCompact P₀.hom] [IsSeparated P₀.hom] [IsProper M.hom]
    (h : P₀ ⟶ P) (t : M ⟶ X),
    IsPullback h (toPoint P₀) g r → IsPullback t (toPoint M) f r →
    ∀ (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom]
      (e : ℕ) [SmoothOfRelativeDimension e G.X.hom] (l : G.X ⟶ P₀) (a : SchemeAction G M),
    (∀ (T : Over (Spec (.of K))) (u : T ⟶ G.X) (x : T ⟶ M) (z : T ⟶ Z),
      z ≫ p = u ≫ l ≫ h → z ≫ q = x ≫ t → z ≫ m = a.act u x ≫ t) →
    let W := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj
      (relativeCompact ℓ f)
    ∀ b : W ⟶ W, IsGeometricAction ℓ sq sa b →
    ∀ (Y : Scheme.{u}) [TopologicalSpace.NoetherianSpace Y]
      (y : Y ⟶ S.left) (w : (point K).left ⟶ Y), w ≫ y = r.left →
      RealizesActionTrace ℓ (pullCapAction ℓ w (pullCapAction ℓ y (actionIntegral ℓ g d b))) e a

end Langlands.Ngo.Support
