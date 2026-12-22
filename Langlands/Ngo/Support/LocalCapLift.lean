import Langlands.Ngo.Support.StalkRows
import Langlands.Geometry.Perverse.GeometricBoundsProof
import Langlands.Geometry.Perverse.ImmersionSupportProof

/-! # Local lifts of generators and their perverse matrices -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y}

/-- A comparison of the evaluation functors on sheaves gives the
corresponding natural identification on ordinary cohomology stalks. -/
def compareStalk (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (m : ℤ) : stalk ℓ X x m ≅ pull ℓ g ⋙ stalk ℓ Y y m :=
  Functor.isoWhiskerLeft (ordinary ℓ X m) θ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (ProEtale.boundedConstructible (coeff ℓ X)).ι
      (leftDerivedUpperStarHomologyIso (Profinite.padicAlgClRingObj ℓ) g m)) (fiber ℓ Y y)

/-- Shift by minus one before taking the ordinary stalk in degree `m`. -/
def capStalkShift [TopologicalSpace.NoetherianSpace Y] (y : Y) (m : ℤ) :
    shiftFunctor (Db ℓ Y) (-1 : ℤ) ⋙ stalk ℓ Y y m ≅ stalk ℓ Y y (m - 1) :=
  let I := (ProEtale.boundedConstructible (coeff ℓ Y)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ Y)
  Functor.isoWhiskerRight (Functor.isoWhiskerRight (I.commShiftIso (-1 : ℤ)) (H m) ≪≫
    Functor.isoWhiskerLeft I ((H 0).shiftIso (-1) m (m - 1) (by omega))) (fiber ℓ Y y)

/-- Transport a local morphism to a degree minus one map on ordinary
stalks of the original complex. -/
def localCapMap [TopologicalSpace.NoetherianSpace Y] (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (C : Db ℓ X) (f : (pull ℓ g).obj C ⟶ ((pull ℓ g).obj C) ⟦(-1 : ℤ)⟧) (m : ℤ) :
    (stalk ℓ X x m).obj C ⟶ (stalk ℓ X x (m - 1)).obj C :=
  (compareStalk ℓ g θ m).hom.app C ≫ (stalk ℓ Y y m).map f ≫
    (capStalkShift ℓ y m).hom.app ((pull ℓ g).obj C) ≫ (compareStalk ℓ g θ (m - 1)).inv.app C

/-- Each generator admits a degree minus one lift after a pointed base
change on which the perverse objects all have the same middle degree. -/
def LocalCapLift (C : Db ℓ X) (B : ℤ → Heart ℓ X) (x : X)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)] : Prop :=
  ∀ v : V, ∃ (Y : Scheme.{u}) (_ : TopologicalSpace.NoetherianSpace Y)
    (g : Y ⟶ X) (y : Y) (_ : g y = x)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (c : ℤ) (f : (pull ℓ g).obj C ⟶ ((pull ℓ g).obj C) ⟦(-1 : ℤ)⟧),
    (∀ n, le ℓ Y c ((pull ℓ g).obj (B n).obj) ∧ ge ℓ Y c ((pull ℓ g).obj (B n).obj)) ∧
    ∀ (m : ℤ) (z : stalkSpace ℓ C x m),
      ExteriorAlgebra.ι (PadicAlgCl ℓ) v • DirectSum.of (stalkSpace ℓ C x) m z =
        DirectSum.of (stalkSpace ℓ C x) (m - 1) (localCapMap ℓ g θ C f m z)

/-- The lift of a generator determines its whole matrix from the stalk
coordinate formulas, including the total degree constraint. -/
def LocalCapLiftStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (C : Db ℓ X) (B : ℤ → Heart ℓ X) (x : X)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)],
    LocalCapLift ℓ C B x V →
    ∀ (a : ∀ n, (B n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (B n).obj⟦-n⟧)
      (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ i : ℤ, supportRow ℓ B x (-i)),
      StalkRowCoordinates ℓ C B a b x e → LocalCapMatrix ℓ C B x V e

end Langlands.Ngo.Support
