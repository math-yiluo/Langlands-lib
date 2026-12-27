import Langlands.Ngo.Support.RelativeKunneth
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.Coherence

/-! # Evaluation in the family and the action on its pulled-back direct image -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 450000

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S G X Z : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  {p : Z ⟶ G} {q m : Z ⟶ X} {g : G ⟶ S} {f : X ⟶ S} [IsProper f.left]

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ

/-- Evaluate the compact direct image of the unit along the map `q`
of a commutative square, using properness of `f`. -/
def productEvaluation (sq : CommSq p q g f) :
    (U p).obj ((U g).obj (relativeCompact ℓ f)) ⟶ 𝟙_ (Db ℓ Z.left) :=
  (boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ sq).inv.app
    (relativeCompact ℓ f) ≫
  (U q).map ((boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ f).counit.app
    (𝟙_ (Db ℓ X.left))) ≫ (Functor.Monoidal.εIso (U q)).inv

/-- After acting on cohomology, evaluation at `m` is evaluation at `q`.
This orientation gives the change from projection to action coordinates. -/
def IsGeometricAction (sq : IsPullback p q g f) (sa : IsPullback p m g f)
    (a : (U g).obj (relativeCompact ℓ f) ⟶ (U g).obj (relativeCompact ℓ f)) : Prop :=
  (U p).map a ≫ productEvaluation ℓ sa.toCommSq = productEvaluation ℓ sq.toCommSq

/-- Evaluation on the product represents maps to the pulled-back compact
direct image. Two product presentations determine a unique automorphism. -/
def GeometricActionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G X Z : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G) (q : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S) [IsProper f.left]
    (sq : IsPullback p q g f),
    let R := Profinite.padicAlgClRingObj ℓ
    let A := (boundedConstructibleUpperStar R ℓ g).obj (relativeCompact ℓ f)
    (∀ B : Db ℓ G.left, Function.Bijective (fun h : B ⟶ A =>
      (boundedConstructibleUpperStar R ℓ p).map h ≫ productEvaluation ℓ sq.toCommSq)) ∧
    ∀ (m : Z ⟶ X) (sa : IsPullback p m g f),
      (∃! a, IsGeometricAction ℓ sq sa a) ∧
      ∀ a, IsGeometricAction ℓ sq sa a → IsIso a

end Langlands.Ngo.Support
