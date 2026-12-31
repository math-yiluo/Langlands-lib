import Langlands.Ngo.Support.TraceHomologyLift
import Langlands.Ngo.Support.QuasiLiftHomology
import Langlands.Ngo.Support.PolarizedCapModel

/-! # The homology complement to the radical of the Tate pairing -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard Langlands.AlgebraicGeometry
open Langlands.Ngo.Counting Langlands.CategoryTheory
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal
attribute [local instance] cupAdditive

/-- Map the degree minus one stalk through the pointed comparison and the
specified factorization to a map out of the homology over the point. -/
def traceHomologyProjection (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K ≠ ℓ)] {X Y : Scheme.{u}} {x : X} {y : Y}
    {r : (point K).left ⟶ X} {g : Y ⟶ X} {w : (point K).left ⟶ Y} (hw : w ≫ g = r)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (E : stalk ℓ Y y (-1) ≅ pull ℓ w ⋙ pointDbGrade ℓ K (-1))
    (H : Db ℓ X) {D : Db ℓ (point K).left} (v : (pull ℓ r).obj H ⟶ D) :
    stalkSpace ℓ H x (-1) →ₗ[PadicAlgCl ℓ] (pointDbGrade ℓ K (-1)).obj D :=
  ((compareStalk ℓ g θ (-1)).hom.app H ≫ E.hom.app ((pull ℓ g).obj H) ≫
    (pointDbGrade ℓ K (-1)).map ((pullVia ℓ hw H).inv ≫ v)).hom

/-- At the point the radical of the pairing on the actual degree minus one
sheaf is the kernel of the homology pushforward along `q` after base change. -/
def HasTraceRadical (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S P P₀ D : Over (Spec (.of K))}
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    [LocallyOfFiniteType P₀.hom] [QuasiCompact P₀.hom] [IsSeparated P₀.hom]
    [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]
    {f : P ⟶ S} {r : point K ⟶ S} {h : P₀ ⟶ P}
    (sf : IsPullback h (toPoint P₀) f r) (d e : ℕ) (q : P₀ ⟶ D)
    {Y : Scheme.{u}} {x : S.left} {y : Y} {g : Y ⟶ S.left} {w : (point K).left ⟶ Y}
    (hw : w ≫ g = r.left)
    (θ : fiber ℓ S.left x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (E : stalk ℓ Y y (-1) ≅ pull ℓ w ⋙ pointDbGrade ℓ K (-1))
    (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj (relativeHomology ℓ f d))) : Prop :=
  let H := relativeHomology ℓ f d
  ∃ z, IsRelativeTraceComparison ℓ sf d z ∧
    ∃ v, IsHomologyPush ℓ (comp_toPoint q) d e v ∧
      ∃ B, IsGeometricFiberPairing ℓ S.left _ ω x B ∧
        LinearMap.ker B = LinearMap.ker (traceHomologyProjection ℓ hw θ E H
          (relativeHomologyMap ℓ sf d z ≫ v))

/-- A geometric quasi-lift is complementary to the radical. The projection
along the specified quotient takes the lifted vectors to their N-fold multiples. -/
def TraceHomologyComplementStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (S P P₀ : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    [LocallyOfFiniteType P₀.hom] [QuasiCompact P₀.hom] [IsSeparated P₀.hom]
    (f : P ⟶ S) (d : ℕ) [SmoothOfRelativeDimension d f.left]
    (r : point K ⟶ S) (h : P₀ ⟶ P) (sf : IsPullback h (toPoint P₀) f r)
    (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
    [GeometricallyConnected G.X.hom] (e : ℕ) [SmoothOfRelativeDimension e G.X.hom],
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M e ≠ 0) →
    ∀ (a : G.X ⟶ P₀) (q : P₀ ⟶ G.X) (N : ℕ), 0 < N → a ≫ q = (𝟙 G.X) ^ N →
    ∀ (Y : Scheme.{u}) (x : S.left) (y : Y) (g : Y ⟶ S.left) (w : (point K).left ⟶ Y)
      (hw : w ≫ g = r.left)
      (θ : fiber ℓ S.left x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
      (E : stalk ℓ Y y (-1) ≅ pull ℓ w ⋙ pointDbGrade ℓ K (-1)),
    let H := relativeHomology ℓ f d
    ∀ (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj H)),
      HasTraceRadical ℓ sf d e q hw θ E ω →
    ∀ j, IsTraceHomologyLift ℓ sf d e a hw j →
      let F := PadicAlgCl ℓ
      let V := (fiberHomology ℓ G.X e 1 : Type (u+1))
      let l := geometricCapMap ℓ g θ w E H j
      ∃ p : stalkSpace ℓ H x (-1) →ₗ[F] V, IsRadicalProjection ω x p ∧
        Function.Bijective (p.comp l) ∧ ∀ z : V, p (l z) = (N : F) • z

end Langlands.Ngo.Support
