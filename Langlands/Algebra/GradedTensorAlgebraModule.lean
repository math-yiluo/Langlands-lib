import Langlands.Algebra.TensorAlgebraModule
import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-! # Grading a tensor product by one of its factors -/

open Function DirectSum
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.TensorAlgebraModule

variable {k A B W : Type*} [Field k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [AddCommGroup W] [Module k W]
  [Module B W] [IsScalarTower k B W]

variable (F : ℕ → Submodule k A)

theorem tmul_mem_decomposeTensor {U : Type*} [AddCommGroup U] [Module k U]
    {i : ℕ} {a : A} (ha : a ∈ F i) (u : U) : a ⊗ₜ[k] u ∈ decomposeTensor F U i :=
  ⟨(⟨a, ha⟩ : F i) ⊗ₜ[k] u, rfl⟩

/-- In the tensor product grading coming from the left algebra, homogeneous
scalars act with their degree on the tensor product module. -/
theorem decomposeTensor_smul
    (hmul : ∀ {i j a a'}, a ∈ F i → a' ∈ F j → a * a' ∈ F (i + j))
    {i j : ℕ} {a : A ⊗[k] B} {w : A ⊗[k] W}
    (ha : a ∈ decomposeTensor F B i) (hw : w ∈ decomposeTensor F W j) :
    letI : Module (A ⊗[k] B) (A ⊗[k] W) := tensorModule k A B A W
    a • w ∈ decomposeTensor F W (i + j) := by
  let : Module (A ⊗[k] B) (A ⊗[k] W) := tensorModule k A B A W
  obtain ⟨a₀, rfl⟩ := ha
  obtain ⟨w₀, rfl⟩ := hw
  let U := decomposeTensor F W (i + j)
  induction a₀ using TensorProduct.inductionOn generalizing w₀ with
  | add a₁ a₂ ha₁ ha₂ =>
    rw [map_add, add_smul]
    exact U.add_mem (ha₁ _) (ha₂ _)
  | tmul a b =>
    induction w₀ using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, smul_add]
      exact U.add_mem hw₁ hw₂
    | tmul a' w =>
      simp only [LinearMap.rTensor_tmul, tmul_smul_tmul, smul_eq_mul]
      exact tmul_mem_decomposeTensor F (hmul a.property a'.property) (b • w)

omit [AddCommGroup W] [Module k W] [Module B W] [IsScalarTower k B W] in
theorem decomposeTensor_mul
    (hmul : ∀ {i j a a'}, a ∈ F i → a' ∈ F j → a * a' ∈ F (i + j))
    {i j : ℕ} {a b : A ⊗[k] B}
    (ha : a ∈ decomposeTensor F B i) (hb : b ∈ decomposeTensor F B j) :
    a * b ∈ decomposeTensor F B (i + j) := by
  obtain ⟨a₀, rfl⟩ := ha
  obtain ⟨b₀, rfl⟩ := hb
  let U := decomposeTensor F B (i + j)
  induction a₀ using TensorProduct.inductionOn generalizing b₀ with
  | add a₁ a₂ ha₁ ha₂ =>
    rw [map_add, add_mul]
    exact U.add_mem (ha₁ _) (ha₂ _)
  | tmul a b =>
    induction b₀ using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, mul_add]
      exact U.add_mem hw₁ hw₂
    | tmul a' w =>
      simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_decomposeTensor F (hmul a.property a'.property) (b * w)

section Representation

variable {G N : Type*} [Group G] [AddCommGroup N] [Module k N]
  (ρ : Representation k G A) (σ : Representation k G N)
  (hF : ∀ g n a, a ∈ F n → ρ g a ∈ F n)

private theorem commute_tprod_inclusion (n : ℕ) (g : G) (z : F n ⊗[k] N) :
    (F n).subtype.rTensor N
      ((ρ.subrepresentation (F n) fun h _ ha ↦ hF h n _ ha).tprod σ g z) =
    ρ.tprod σ g ((F n).subtype.rTensor N z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a u =>
    simp only [Representation.tprod_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    rfl
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

include hF in
theorem decomposeTensor_invariant (g : G) (n : ℕ) (v : A ⊗[k] N)
    (hv : v ∈ decomposeTensor F N n) : ρ.tprod σ g v ∈ decomposeTensor F N n := by
  obtain ⟨z, rfl⟩ := hv
  exact ⟨(ρ.subrepresentation (F n) fun h _ ha ↦ hF h n _ ha).tprod σ g z,
    commute_tprod_inclusion F ρ σ hF n g z⟩

/-- The degree in the first factor identifies the homogeneous tensor
subrepresentation with the tensor product of the corresponding summand
and the full second representation. -/
noncomputable def decomposeTensor_repEquiv [DirectSum.Decomposition F] (n : ℕ) :
    ((ρ.subrepresentation (F n) fun g _ ha ↦ hF g n _ ha).tprod σ).Equiv
      ((ρ.tprod σ).subrepresentation (decomposeTensor F N n)
        fun g _ hv ↦ decomposeTensor_invariant F ρ σ hF g n _ hv) :=
  Representation.Equiv.mk (decomposeTensorEquiv F N n) fun g ↦ LinearMap.ext fun z ↦
    Subtype.ext (commute_tprod_inclusion F ρ σ hF n g z)

end Representation

end Langlands.Algebra.TensorAlgebraModule
