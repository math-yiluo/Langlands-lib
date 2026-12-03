import Langlands.Algebra.RosatiSymmetricQuotient
import Langlands.LinearAlgebra.FiniteCoefficientGraphs
import Langlands.LinearAlgebra.SquareZeroGraphPairing

/-! # Rosati forms from a coefficient-natural family of graphs -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.LinearAlgebra.SquareZeroTensorGraph

open Langlands.Algebra.RosatiSymmetric
open SquareZeroGraphPairing (formEquiv formEquiv_mapCoefficients)

variable {k P Q D : Type*} [Field k]
  [AddCommGroup P] [Module k P] [Module.Finite k P] [AddCommGroup Q] [Module k Q]
  [Star D] (ρ : D → Module.End k P)

variable (W : ∀ n : ℕ, Submodule k (P →ₗ[k] (Fin n → k) ⊗[k] Q))
  (hW : ∀ {n m : ℕ} (φ : (Fin n → k) →ₗ[k] (Fin m → k)) {f}, f ∈ W n →
    mapGraphCoefficients φ f ∈ W m)
  (b : Q ≃ₗ[k] Module.Dual k P)
  (h₁ : ∀ (f : P →ₗ[k] (Fin 1 → k) ⊗[k] Q), f ∈ W 1 ↔ formEquiv b f ∈ forms ρ (I := Fin 1 → k))

private theorem mem_forms_iff_coordinate_forms {n : ℕ} (f : P →ₗ[k] (Fin n → k) ⊗[k] Q) :
    formEquiv b f ∈ forms ρ (I := Fin n → k) ↔
    ∀ i : Fin n, formEquiv b (mapGraphCoefficients (projectCoordinate k i) f) ∈ forms ρ (I := Fin 1 → k) := by
  have he (i : Fin n) (x y : P) :
      formEquiv b (mapGraphCoefficients (projectCoordinate k i) f) x y =
        projectCoordinate k i (formEquiv b f x y) :=
    formEquiv_mapCoefficients b (projectCoordinate k i) f x y
  constructor
  · intro h i
    refine ⟨fun x y => ?_, fun a x y => ?_⟩
    · rw [he, he, h.1 x y]
    · rw [he, he, h.2 a x y]
  · intro h
    constructor
    · intro x y
      funext i
      have hi := congrFun ((h i).1 x y) (0 : Fin 1)
      rwa [he, he] at hi
    · intro a x y
      funext i
      have hi := congrFun ((h i).2 a x y) (0 : Fin 1)
      rwa [he, he] at hi

include hW h₁ in
/-- Coefficientwise testing extends the comparison at one coefficient to
every finite coefficient space. -/
theorem mem_graphSubmodule_iff_forms {n : ℕ} (f : P →ₗ[k] (Fin n → k) ⊗[k] Q) :
    f ∈ W n ↔ formEquiv b f ∈ forms ρ (I := Fin n → k) := by
  rw [mem_graphSubmodule_iff_coordinates W hW, mem_forms_iff_coordinate_forms ρ b]
  exact forall_congr' fun i => h₁ (mapGraphCoefficients (projectCoordinate k i) f)

/-- The natural equivalence between the graph submodule and the Rosati forms. -/
def finiteGraphFormsEquiv (n : ℕ) : W n ≃ forms ρ (I := Fin n → k) :=
  Equiv.subtypeEquiv (formEquiv b).toEquiv (mem_graphSubmodule_iff_forms ρ W hW b h₁)

@[simp] theorem finiteGraphFormsEquiv_apply {n : ℕ} (f : W n) (x y : P) :
    (finiteGraphFormsEquiv ρ W hW b h₁ n f).val x y = formEquiv b f.val x y := rfl

/-- The equivalence applies any coefficient map to the values of the form. -/
theorem finiteGraphFormsEquiv_map {n m : ℕ} (φ : (Fin n → k) →ₗ[k] (Fin m → k)) (f : W n) :
    finiteGraphFormsEquiv ρ W hW b h₁ m ⟨mapGraphCoefficients φ f.val, hW φ f.property⟩ =
      mapCoefficients ρ φ (finiteGraphFormsEquiv ρ W hW b h₁ n f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact formEquiv_mapCoefficients b φ f.val x y

end Langlands.LinearAlgebra.SquareZeroTensorGraph
