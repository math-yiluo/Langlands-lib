import Langlands.LinearAlgebra.SquareZeroTensorGraph
import Mathlib.LinearAlgebra.Pi

/-! # Determining finite-coefficient graph submodules by one coefficient -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.LinearAlgebra.SquareZeroTensorGraph

variable {k P Q : Type*} [CommRing k] [AddCommGroup P] [Module k P]
  [AddCommGroup Q] [Module k Q]
  {I J : Type*} [AddCommGroup I] [Module k I] [AddCommGroup J] [Module k J]

/-- Apply a coefficient map to the values of a graph parameter. -/
def mapGraphCoefficients (φ : I →ₗ[k] J) :
    (P →ₗ[k] I ⊗[k] Q) →ₗ[k] (P →ₗ[k] J ⊗[k] Q) where
  toFun f := (TensorProduct.map φ LinearMap.id).comp f
  map_add' f g := by
    ext p
    simp
  map_smul' r f := by
    ext p
    simp

@[simp] theorem mapGraphCoefficients_apply (φ : I →ₗ[k] J) (f : P →ₗ[k] I ⊗[k] Q) (p : P) :
    mapGraphCoefficients φ f p = TensorProduct.map φ LinearMap.id (f p) := rfl

variable (k)

/-- Read one coordinate as a coefficient function on `Fin 1`. -/
def projectCoordinate {n : ℕ} (i : Fin n) : (Fin n → k) →ₗ[k] (Fin 1 → k) :=
  LinearMap.pi (fun _ => LinearMap.proj i)

/-- Place the unique coefficient of a function on `Fin 1` at the chosen coordinate. -/
def insertCoordinate {n : ℕ} (i : Fin n) : (Fin 1 → k) →ₗ[k] (Fin n → k) :=
  (LinearMap.single (R := k) (φ := fun _ : Fin n => k) i).comp (LinearMap.proj 0)

variable {k}

private theorem tensor_sum_coordinates {n : ℕ} (x : (Fin n → k) ⊗[k] Q) :
    (∑ i : Fin n, TensorProduct.map (insertCoordinate k i) LinearMap.id
        (TensorProduct.map (projectCoordinate k i) LinearMap.id x)) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a q =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.sum_tmul]
    congr 1
    funext j
    simp [projectCoordinate, insertCoordinate, LinearMap.single_apply, Pi.single_apply,
      Finset.sum_apply]
  | add z w hz hw =>
    simp only [map_add, Finset.sum_add_distrib, hz, hw]

/-- The graph parameter is the sum of its separately supported coordinates. -/
theorem sum_graph_coordinates {n : ℕ} (f : P →ₗ[k] (Fin n → k) ⊗[k] Q) :
    (∑ i : Fin n, mapGraphCoefficients (insertCoordinate k i)
        (mapGraphCoefficients (projectCoordinate k i) f)) = f := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.sum_apply, mapGraphCoefficients_apply]
  exact tensor_sum_coordinates (f p)

/-- A family of graph submodules preserved by all linear coefficient maps
is determined by its one-coefficient submodule, including at the empty
coefficient space. -/
theorem mem_graphSubmodule_iff_coordinates
    (W : ∀ n : ℕ, Submodule k (P →ₗ[k] (Fin n → k) ⊗[k] Q))
    (hW : ∀ {n m : ℕ} (φ : (Fin n → k) →ₗ[k] (Fin m → k)) {f}, f ∈ W n →
      mapGraphCoefficients φ f ∈ W m)
    {n : ℕ} (f : P →ₗ[k] (Fin n → k) ⊗[k] Q) :
    f ∈ W n ↔ ∀ i : Fin n, mapGraphCoefficients (projectCoordinate k i) f ∈ W 1 := by
  constructor
  · intro h i
    exact hW (projectCoordinate k i) h
  · intro h
    rw [← sum_graph_coordinates f]
    exact (W n).sum_mem fun i _ => hW (insertCoordinate k i) (h i)

end Langlands.LinearAlgebra.SquareZeroTensorGraph
