import Langlands.Ngo.Support.RelativeKunneth
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ShriekCompositionPadicAlgCl

/-! # Covariance of relative homology on smooth schemes -/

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

/-- Compact composition for a commuting triangle. -/
def compactTriangle (w : f ≫ h = g) (A : Db ℓ X.left) :
    (L g).obj A ≅ (L h).obj ((L f).obj A) :=
  eqToIso (congrArg (fun j : X ⟶ S => (L j).obj A) w.symm) ≪≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ f h).app A

/-- First factor the compact image along the triangle, then apply the map of
coefficient complexes on `Y`. -/
def compactAlong (w : f ≫ h = g) {A : Db ℓ X.left} {B : Db ℓ Y.left}
    (t : (L f).obj A ⟶ B) : (L g).obj A ⟶ (L h).obj B :=
  (compactTriangle ℓ w A).hom ≫ (L h).map t

/-- Covariant homology push must arise from a map of the Tate sources after
compact image on the target scheme, and it must preserve the smooth traces. -/
def IsHomologyPush (w : f ≫ h = g) (d e : ℕ)
    (u : relativeHomology ℓ g d ⟶ relativeHomology ℓ h e) : Prop :=
  (∃ t : (L f).obj (T X d (2 * d)) ⟶ T Y e (2 * e), u = compactAlong ℓ w t) ∧
  u ≫ smoothTrace ℓ h e = smoothTrace ℓ g d

/-- Homology pushes exist uniquely and compose for arbitrary maps between
smooth schemes over the same base, including changes of relative dimension. -/
def HomologyPushStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S X : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (g : X ⟶ S) (d : ℕ) [SmoothOfRelativeDimension d g.left],
    IsHomologyPush ℓ (Category.id_comp g) d d (𝟙 _) ∧
    ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      [IsSeparated Y.hom] (h : Y ⟶ S) (e : ℕ) [SmoothOfRelativeDimension e h.left]
      (f : X ⟶ Y) (w : f ≫ h = g),
      (∃! u, IsHomologyPush ℓ w d e u) ∧
      ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
        [IsSeparated Z.hom] (j : Z ⟶ S) (b : ℕ) [SmoothOfRelativeDimension b j.left]
        (l : Y ⟶ Z) (w' : l ≫ j = h) (u : relativeHomology ℓ g d ⟶ relativeHomology ℓ h e)
        (v : relativeHomology ℓ h e ⟶ relativeHomology ℓ j b),
        IsHomologyPush ℓ w d e u → IsHomologyPush ℓ w' e b v →
          IsHomologyPush ℓ (show (f ≫ l) ≫ j = g by rw [Category.assoc, w', w]) d b (u ≫ v)

end Langlands.Ngo.Support
