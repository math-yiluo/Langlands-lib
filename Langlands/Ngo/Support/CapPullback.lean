import Langlands.Ngo.Support.StrictLocalCap
import Langlands.Geometry.Perverse.GeometricBoundsProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStarDeltaShift

/-! # Pullback of degree minus one cap operators -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Functor.LaxMonoidal
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj CategoryTheory.Functor

universe u

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] (g : Y ⟶ X)

/-- Restrict the strong monoidal structure of derived pullback to the two
bounded constructible subcategories. -/
local instance capPullMonoidal : (pull ℓ g).Monoidal := by
  unfold pull
  exact ObjectProperty.monoidalLift _ _

/-- Transport a shifted unit map by the unit and shift isomorphisms. -/
def pullCapClass {H : Db ℓ X} (a : (𝟙_ (Db ℓ X)) ⟦(1 : ℤ)⟧ ⟶ H) :
    (𝟙_ (Db ℓ Y)) ⟦(1 : ℤ)⟧ ⟶ (pull ℓ g).obj H :=
  (ε (pull ℓ g))⟦(1 : ℤ)⟧' ≫ ((pull ℓ g).commShiftIso (1 : ℤ)).inv.app (𝟙_ _) ≫
    (pull ℓ g).map a

/-- An action pulled back using the tensor comparison. -/
def pullCapAction {H A : Db ℓ X} (c : H ⊗ A ⟶ A) :
    (pull ℓ g).obj H ⊗ (pull ℓ g).obj A ⟶ (pull ℓ g).obj A :=
  μ (pull ℓ g) H A ≫ (pull ℓ g).map c

/-- Pullback commutes with cap generators and preserves intertwiners of
supplied actions, also when the new class is only defined on the source. -/
def CapPullbackStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X Y : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] (g : Y ⟶ X)
    (H A : Db ℓ X) (c : H ⊗ A ⟶ A),
    (∀ a, (pull ℓ g).map (capGenerator ℓ c a) ≫
        ((pull ℓ g).commShiftIso (-1 : ℤ)).hom.app A =
      capGenerator ℓ (pullCapAction ℓ g c) (pullCapClass ℓ g a)) ∧
    ∀ (B : Db ℓ X) (d : H ⊗ B ⟶ B) (b : A ⟶ B), c ≫ b = H ◁ b ≫ d →
      pullCapAction ℓ g c ≫ (pull ℓ g).map b =
        (pull ℓ g).obj H ◁ (pull ℓ g).map b ≫ pullCapAction ℓ g d ∧
      ∀ v, (pull ℓ g).map b ≫ capGenerator ℓ (pullCapAction ℓ g d) v =
        capGenerator ℓ (pullCapAction ℓ g c) v ≫ ((pull ℓ g).map b)⟦(-1 : ℤ)⟧'

end Langlands.Ngo.Support
