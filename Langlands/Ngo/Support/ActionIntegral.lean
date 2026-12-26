import Langlands.Ngo.Support.HomologyPush

/-! # Integrating endomorphisms on a smooth parameter space -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 900000

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {g : X ⟶ S} {h : Y ⟶ S} {f : X ⟶ Y}

local notation "L" => boundedConstructibleLowerShriek ℓ
local notation "T" => boundedConstructibleTateTwist ℓ

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ

/-- Act on the second factor under the projection isomorphism. -/
def projectedEnd (g : X ⟶ S) (K : Db ℓ X.left) {A : Db ℓ S.left}
    (a : (U g).obj A ⟶ (U g).obj A) :
    (L g).obj K ⊗ A ⟶ (L g).obj K ⊗ A :=
  let P := boundedConstructibleExceptionalProjectionMorphism ℓ g K A
  P ≫ (L g).map (K ◁ a) ≫ inv P

/-- After the action, integrate in the parameter using the smooth trace. -/
def actionIntegral (g : X ⟶ S) (d : ℕ) {A : Db ℓ S.left}
    (a : (U g).obj A ⟶ (U g).obj A) : relativeHomology ℓ g d ⊗ A ⟶ A :=
  projectedEnd ℓ g (T X d (2 * d)) a ≫ smoothTrace ℓ g d ▷ A ≫ (λ_ A).hom

/-- Identify the pullback for a composite with the iterated pullback. -/
def actionTriangle (w : f ≫ h = g) (A : Db ℓ S.left) :
    (U g).obj A ≅ (U f).obj ((U h).obj A) :=
  eqToIso (congrArg (fun j : X ⟶ S => (U j).obj A) w.symm) ≪≫
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f h).app A

/-- Integration respects intertwiners and restriction along a map of smooth
parameter spaces with the corresponding homology push. -/
def ActionIntegralStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S X : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (g : X ⟶ S) (d : ℕ) [SmoothOfRelativeDimension d g.left]
    (A : Db ℓ S.left),
    let P := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g
    ∀ a : P.obj A ⟶ P.obj A,
    (IsIso a → IsIso (projectedEnd ℓ g (boundedConstructibleTateTwist ℓ X d (2 * d)) a)) ∧
    (∀ (B : Db ℓ S.left) (b : P.obj B ⟶ P.obj B) (v : A ⟶ B),
      a ≫ P.map v = P.map v ≫ b →
      actionIntegral ℓ g d a ≫ v = relativeHomology ℓ g d ◁ v ≫ actionIntegral ℓ g d b) ∧
    ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      [IsSeparated Y.hom] (h : Y ⟶ S) (e : ℕ) [SmoothOfRelativeDimension e h.left]
      (f : X ⟶ Y) (w : f ≫ h = g),
      let Q := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h
      ∀ (b : Q.obj A ⟶ Q.obj A) (u : relativeHomology ℓ g d ⟶ relativeHomology ℓ h e),
      IsHomologyPush ℓ w d e u →
      a ≫ (actionTriangle ℓ w A).hom = (actionTriangle ℓ w A).hom ≫
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).map b →
      actionIntegral ℓ g d a = u ▷ A ≫ actionIntegral ℓ h e b
