import Langlands.Ngo.Support.TraceComparison
import Langlands.Ngo.Support.HomologyPush
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalComp

/-! # The homology map in the geometric trace comparison -/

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

/-- Identify pullback by a map with iterated pullback along a given factorization. -/
def pullVia (ℓ : ℕ) [Fact ℓ.Prime] {S Y Z : Scheme.{u}} {r : Z ⟶ S}
    {y : Y ⟶ S} {w : Z ⟶ Y} (hw : w ≫ y = r) (H : Db ℓ S) :
    (pull ℓ r).obj H ≅ (pull ℓ w).obj ((pull ℓ y).obj H) :=
  eqToIso (congrArg (fun f => (pull ℓ f).obj H) hw.symm) ≪≫
    ObjectProperty.isoMk _ ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) w y).app H.obj)

/-- Transport the homology map to the geometric fibre of the parameter
scheme by the trace-normalized base change. It must be the covariant
homology push of the specified map of smooth parameters. -/
def IsTraceHomologyLift (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S P P₀ D : Over (Spec (.of K))}
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    [LocallyOfFiniteType P₀.hom] [QuasiCompact P₀.hom] [IsSeparated P₀.hom]
    [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]
    {g : P ⟶ S} {r : point K ⟶ S} {h : P₀ ⟶ P}
    (sg : IsPullback h (toPoint P₀) g r) (d e : ℕ) (l : D ⟶ P₀)
    {Y : Scheme.{u}} {y : Y ⟶ S.left} {w : (point K).left ⟶ Y} (hw : w ≫ y = r.left)
    (j : fiberHomologyComplex ℓ D e ⟶ (pull ℓ w).obj ((pull ℓ y).obj (relativeHomology ℓ g d))) : Prop :=
  ∃ z, IsRelativeTraceComparison ℓ sg d z ∧ IsIso (relativeHomologyMap ℓ sg d z) ∧
    IsHomologyPush ℓ (comp_toPoint l) e d
      (j ≫ (pullVia ℓ hw (relativeHomology ℓ g d)).inv ≫ relativeHomologyMap ℓ sg d z)

/-- Pull back a family action and restrict it along the geometric
homology push. The resulting action realizes the trace for the specified
proper group on the fibre. -/
def TraceHomologyLiftStatement : Prop :=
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
    (h : P₀ ⟶ P) (t : M ⟶ X)
    (sg : IsPullback h (toPoint P₀) g r), IsPullback t (toPoint M) f r →
    ∀ (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom]
      (e : ℕ) [SmoothOfRelativeDimension e G.X.hom] (l : G.X ⟶ P₀) (a : SchemeAction G M),
    (∀ (T : Over (Spec (.of K))) (u : T ⟶ G.X) (x : T ⟶ M) (z : T ⟶ Z),
      z ≫ p = u ≫ l ≫ h → z ≫ q = x ≫ t → z ≫ m = a.act u x ≫ t) →
    let W := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj
      (relativeCompact ℓ f)
    ∀ b : W ⟶ W, IsGeometricAction ℓ sq sa b →
    ∀ (Y : Scheme.{u}) [TopologicalSpace.NoetherianSpace Y]
      (y : Y ⟶ S.left) (w : (point K).left ⟶ Y) (hw : w ≫ y = r.left),
      let B := (pull ℓ w).obj ((pull ℓ y).obj (relativeCompact ℓ f))
      ∃ j, IsTraceHomologyLift ℓ sg d e l hw j ∧
        RealizesActionTrace ℓ (j ▷ B ≫ pullCapAction ℓ w
          (pullCapAction ℓ y (actionIntegral ℓ g d b))) e a

end Langlands.Ngo.Support
