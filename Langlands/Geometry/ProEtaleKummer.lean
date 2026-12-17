import WeilConjectures.AlgebraicGeometry.CartierReductionData
import WeilConjectures.AlgebraicGeometry.ProEtale.RepleteAddCommGrp

/-! # The pro-étale Kummer sequence of compatible roots -/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.ProEt

universe u

namespace Langlands.Geometry

namespace ProEtaleKummer

variable (X : Scheme.{u}) (ℓ : ℕ)

/-- The tower of multiplicative groups with the ℓth power transition. -/
def units : ℕᵒᵖ ⥤ Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
  Functor.ofOpSequence (X := fun _ => gmSheaf X) (fun _ => ℓ • 𝟙 (gmSheaf X))

lemma units_map (n : ℕ) :
    (units X ℓ).map (homOfLE (Nat.le_succ n)).op = ℓ • 𝟙 (gmSheaf X) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- Inclusion of the compatible roots of unity into the tower of units. -/
def inclusion : rootsOfUnityTower X ℓ ⟶ units X ℓ :=
  NatTrans.ofOpSequence (F := rootsOfUnityTower X ℓ) (G := units X ℓ) (fun n => kernel.ι ((ℓ ^ n) • 𝟙 (gmSheaf X))) (by
    intro n
    rw [rootsOfUnityTower_map, units_map]
    exact rootsOfUnityTransition_ι X (ℓ ^ n) ℓ)

/-- The first projection, with the inverse limit of roots on its left. -/
def sequence : ShortComplex (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk (limMap (inclusion X ℓ)) (limit.π (units X ℓ) (op 0)) (by
    rw [limMap_π]
    change _ ≫ kernel.ι ((ℓ ^ 0) • 𝟙 (gmSheaf X)) = 0
    have h := kernel.condition ((ℓ ^ 0) • 𝟙 (gmSheaf X))
    have e : kernel.ι ((ℓ ^ 0) • 𝟙 (gmSheaf X)) = 0 := by
      simpa only [pow_zero, one_smul, Category.comp_id] using h
    rw [e]
    exact comp_zero)

end ProEtaleKummer

open ProEtaleKummer

/-- Exactness and reduction of the pro-étale Kummer sequence to all finite levels. -/
def ProEtaleKummerStatement : Prop :=
  ∀ (X : Scheme.{u}) (ℓ : ℕ), 0 < ℓ → IsUnit (ℓ : Γ(X, ⊤)) →
    (sequence X ℓ).ShortExact ∧ ∀ n : ℕ,
      (sequence X ℓ).f ≫ limit.π (units X ℓ) (op n) =
        limit.π (rootsOfUnityTower X ℓ) (op n) ≫ kernel.ι ((ℓ ^ n) • 𝟙 (gmSheaf X)) ∧
      limit.π (units X ℓ) (op n) ≫ ((ℓ ^ n) • 𝟙 (gmSheaf X)) = (sequence X ℓ).g

end Langlands.Geometry
