import Langlands.Ngo.Support.GeometricAction

/-! # The double transpose of the proper Künneth map -/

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
  {p : Z ⟶ G} {q : Z ⟶ X} {g : G ⟶ S} {f : X ⟶ S} [IsProper f.left]

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
local notation "L" => boundedConstructibleLowerShriek ℓ
local notation "J" => boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ
local notation "T" => boundedConstructibleTateTwist ℓ

/-- Transpose the projection formula through the proper adjunction for `g`. -/
def parameterEvaluation (g : G ⟶ S) [IsProper g.left] (K : Db ℓ G.left) (A : Db ℓ S.left) :
    (U g).obj ((L g).obj K ⊗ A) ⟶ K ⊗ (U g).obj A :=
  (U g).map (boundedConstructibleExceptionalProjectionMorphism ℓ g K A) ≫
    (J g).counit.app (K ⊗ (U g).obj A)

/-- Evaluate first along the parameter and then along the other projection. -/
def productTranspose [IsProper g.left] (sq : CommSq p q g f) (d : ℕ)
    (r : (U p).obj (T G d (2 * d)) ≅ T Z d (2 * d)) :
    (U q).obj ((U f).obj (relativeHomology ℓ g d ⊗ relativeCompact ℓ f)) ⟶ T Z d (2 * d) :=
  let K := T G d (2 * d)
  let A := relativeCompact ℓ f
  (boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ sq).hom.app
    (relativeHomology ℓ g d ⊗ A) ≫
    (U p).map (parameterEvaluation ℓ g K A) ≫
    Functor.OplaxMonoidal.δ (U p) K ((U g).obj A) ≫
    (U p).obj K ◁ productEvaluation ℓ sq ≫ (ρ_ _).hom ≫ r.hom

/-- Proper Künneth is adjoint to the two evaluations on the product. -/
def KunnethTransposeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G X Z : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G) (q : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S) [IsProper f.left]
    [IsProper g.left] [IsProper q.left] (sq : IsPullback p q g f) (d : ℕ)
    (r : (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p).obj
      (boundedConstructibleTateTwist ℓ G d (2 * d)) ≅ boundedConstructibleTateTwist ℓ Z d (2 * d)),
    relativeKunnethMap ℓ sq d r =
      (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ f).homEquiv _ _
        ((boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ q).homEquiv _ _
          (productTranspose ℓ sq.toCommSq d r))

end Langlands.Ngo.Support
