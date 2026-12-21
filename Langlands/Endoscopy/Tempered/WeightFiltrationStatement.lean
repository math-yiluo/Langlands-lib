import Langlands.Endoscopy.Tempered.GradedAxesStatement
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace duality and commutator lifting in a weight filtration -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix

/-- Endomorphisms raising every step of the weight filtration by at least `k`. -/
def weightMaps {F ι : Type} [Field F] [Fintype ι]
    (W : ℤ → Submodule F (ι → F)) (k : ℤ) : Submodule F (Matrix ι ι F) where
  carrier := {z | ∀ a : ℤ, ∀ v ∈ gradeAtLeast W a, z *ᵥ v ∈ gradeAtLeast W (a + k)}
  zero_mem' := by simp
  add_mem' {z t} hz ht := by
    intro a v hv
    rw [add_mulVec]
    exact Submodule.add_mem _ (hz a v hv) (ht a v hv)
  smul_mem' c z hz := by
    intro a v hv
    rw [smul_mulVec]
    exact Submodule.smul_mem _ c (hz a v hv)

/-- Extend a lifting hypothesis in homogeneous degrees to entire filtration
steps, and identify their annihilators for the trace pairing. -/
def WeightFiltrationStatement : Prop :=
  ∀ {F ι : Type} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]
    (h x : Matrix ι ι F) (L : Submodule F (Matrix ι ι F)),
    (∀ z ∈ L, h * z - z * h ∈ L) →
    (∀ z ∈ L, (∀ y ∈ L, (z * y).trace = 0) → z = 0) →
    let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : F)
    (⨆ i, W i) = ⊤ →
    (∀ d : ℤ, 0 < d → ∀ z ∈ L, h * z - z * h = (d : F) • z →
      ∃ y ∈ L, h * y - y * h = ((d - 2 : ℤ) : F) • y ∧ x * y - y * x = z) →
    (∀ k : ℤ, ∀ z ∈ L, z ∈ weightMaps W k ↔
      ∀ y ∈ L, y ∈ weightMaps W (1 - k) → (z * y).trace = 0) ∧
    ∀ k : ℤ, 0 < k → ∀ z ∈ L, z ∈ weightMaps W k →
      ∃ y ∈ L, y ∈ weightMaps W (k - 2) ∧ x * y - y * x = z

end Langlands.Endoscopy.Tempered
