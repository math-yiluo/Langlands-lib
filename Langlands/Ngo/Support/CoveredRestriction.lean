import Langlands.Ngo.Support.ActionRestriction
import Langlands.Ngo.Support.GeometricShear
import Langlands.Ngo.Support.LocalProductGenerators

/-! # Restriction to an action with a translation cover -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Ngo.Counting Langlands.Geometry.Perverse
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Restricting a smooth parameter to a proper smooth group acting with a
translation cover gives the comparison of cap actions on complexes. -/
def CoveredRestrictionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (P M Z : Over (Spec (.of K)))
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    [IsProper M.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ P) (q m : Z ⟶ M)
    (sq : IsPullback p q (toPoint P) (toPoint M))
    (sa : IsPullback p m (toPoint P) (toPoint M))
    (d : ℕ) [SmoothOfRelativeDimension d P.hom]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom]
    (e : ℕ) [SmoothOfRelativeDimension e G.X.hom] (h : G.X ⟶ P) (a : SchemeAction G M),
    HasTranslationCover a →
    (∀ (T : Over (Spec (.of K))) (u : T ⟶ G.X) (z : T ⟶ Z),
      z ≫ p = u ≫ h → z ≫ m = a.act u (z ≫ q)) →
    let W := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
      (toPoint P)).obj (relativeCompact ℓ (toPoint M))
    ∀ b : W ⟶ W, IsGeometricAction ℓ sq sa b →
      HasCoveredShear ℓ (actionIntegral ℓ (toPoint P) d b) G e

end Langlands.Ngo.Support
