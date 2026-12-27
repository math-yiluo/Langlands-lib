import Langlands.Ngo.Support.GeometricAction

/-! # Comparing geometric actions in a commutative cube -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 600000

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S S' G G' X X' : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType S'.hom] [QuasiCompact S'.hom] [IsSeparated S'.hom]
  [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
  [LocallyOfFiniteType G'.hom] [QuasiCompact G'.hom] [IsSeparated G'.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  {f : X ⟶ S} {f' : X' ⟶ S'} [IsProper f.left] [IsProper f'.left]
  {t : X' ⟶ X} {r : S' ⟶ S} {h : G' ⟶ G} {g : G ⟶ S} {g' : G' ⟶ S'}

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
local notation "J" => boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ

/-- The coefficient map evaluates at a point of the source family by
evaluating at its image in the target family. -/
def IsEvaluationMap (sf : CommSq t f' f r)
    (b : (U r).obj (relativeCompact ℓ f) ⟶ relativeCompact ℓ f') : Prop :=
  (U f').map b ≫ (J f').counit.app (𝟙_ (Db ℓ X'.left)) = productEvaluation ℓ sf.flip

/-- Transport a map of coefficient complexes to the parameter spaces. -/
def actionComparison (sg : CommSq h g' g r)
    (b : (U r).obj (relativeCompact ℓ f) ⟶ relativeCompact ℓ f') :
    (U h).obj ((U g).obj (relativeCompact ℓ f)) ⟶ (U g').obj (relativeCompact ℓ f') :=
  (boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ sg).inv.app
    (relativeCompact ℓ f) ≫ (U g').map b

/-- A morphism between two pairs of product presentations intertwines the
geometric actions via the coefficient map characterized by evaluation. -/
def ActionCubeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S S' G G' X X' Z Z' : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType S'.hom] [QuasiCompact S'.hom] [IsSeparated S'.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType G'.hom] [QuasiCompact G'.hom] [IsSeparated G'.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
    (p : Z ⟶ G) (q m : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S) [IsProper f.left]
    (p' : Z' ⟶ G') (q' m' : Z' ⟶ X') (g' : G' ⟶ S') (f' : X' ⟶ S') [IsProper f'.left]
    (sq : IsPullback p q g f) (sa : IsPullback p m g f)
    (sq' : IsPullback p' q' g' f') (sa' : IsPullback p' m' g' f')
    (r : S' ⟶ S) (h : G' ⟶ G) (t : X' ⟶ X) (v : Z' ⟶ Z)
    (sg : CommSq h g' g r) (sf : CommSq t f' f r),
    CommSq v p' p h → CommSq v q' q t → CommSq v m' m t →
    let R := Profinite.padicAlgClRingObj ℓ
    let W := (boundedConstructibleUpperStar R ℓ g).obj (relativeCompact ℓ f)
    let W' := (boundedConstructibleUpperStar R ℓ g').obj (relativeCompact ℓ f')
    ∀ (b : (boundedConstructibleUpperStar R ℓ r).obj (relativeCompact ℓ f) ⟶ relativeCompact ℓ f')
      (a : W ⟶ W) (a' : W' ⟶ W'),
      IsEvaluationMap ℓ sf b → IsGeometricAction ℓ sq sa a → IsGeometricAction ℓ sq' sa' a' →
        (boundedConstructibleUpperStar R ℓ h).map a ≫ actionComparison ℓ sg b =
          actionComparison ℓ sg b ≫ a'

end Langlands.Ngo.Support
