import Langlands.Geometry.RationalChern
import Mathlib.AlgebraicGeometry.Limits

/-! # A tensor-unit source for the rational Chern class -/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

open Perverse RationalChern

namespace ChernSource

attribute [local instance 100001] CondensedRing.monoidal_upperStar

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- The free module on the tensor unit has the regular action. -/
private def regularIso (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] :
    (Mod.free R).obj (𝟙_ _) ≅ Mod.regular R := by
  apply Mod.isoMk (ρ_ R)
  change (α_ R R (𝟙_ _)).inv ≫ MonObj.mul ▷ _ ≫ (ρ_ R).hom =
    R ◁ (ρ_ R).hom ≫ MonObj.mul
  rw [rightUnitor_naturality, ← Category.assoc]
  congr 1
  monoidal

/-- The constant integer sheaf is the sheafification of the presheaf tensor unit. -/
def basic : source ℓ X ≅ 𝟙_ (Modules ℓ X) :=
  regularIso X (coeff ℓ X)

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The unit comparison for the strong monoidal pullback. -/
def pullUnit : (pull ℓ g).obj (𝟙_ _) ≅ 𝟙_ _ :=
  (Functor.Monoidal.εIso (pull ℓ g)).symm

/-- Transport the distinguished generator from a base scheme. -/
def fromBase : 𝟙_ (Modules ℓ X) ⟶ source ℓ X :=
  (pullUnit ℓ g).inv ≫ (pull ℓ g).map (basic ℓ Y).inv ≫ pullSource ℓ g

/-- Use the terminal scheme as common base. -/
def generator (Z : Scheme.{u}) : 𝟙_ (Modules ℓ Z) ⟶ source ℓ Z :=
  fromBase ℓ (terminal.from Z)

end ChernSource

open ChernSource

/-- The rational Chern class has a functorial identification of its source with the unit. -/
def ChernSourceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (X : Scheme.{u}), IsIso (generator ℓ X)) ∧
    ∀ (X Y : Scheme.{u}) (g : X ⟶ Y),
      (pull ℓ g).map (generator ℓ Y) ≫ pullSource ℓ g =
        (pullUnit ℓ g).hom ≫ generator ℓ X

end Langlands.Geometry
