import Langlands.LinearAlgebra.GMFamilies

/-! # Positive rational functions on the absolute roots -/

noncomputable section
open Classical Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : Finset E) (B : E → ℚ)

/-- Connectivity by chains of nonorthogonal absolute roots. -/
def SameComponent (α β : E) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ R ∧ y ∈ R ∧ ⟪x, y⟫ ≠ 0) α β

/-- The conditions of MW II.1.8 on each component, including invariance under
negation and the generating reflections of the Weyl group. -/
def AdmissibleB : Prop :=
  (∀ α ∈ R, 0 < B α ∧ B (-α) = B α) ∧
  (∀ α ∈ R, ∀ β ∈ R, B (β - (2 * ⟪β, α⟫ / ⟪α, α⟫) • α) = B β) ∧
  ∀ α ∈ R,
    (∀ β ∈ R, SameComponent R α β → B β = B α) ∨
    (∀ β ∈ R, SameComponent R α β →
      (B β : ℝ) / ⟪β, β⟫ = (B α : ℝ) / ⟪α, α⟫)

/-- The full conditions on `B` with `act` the quasi-split Galois action on roots. -/
def IsRootFunctionB {Γ : Type*} (act : Γ → E → E) : Prop :=
  AdmissibleB R B ∧ ∀ σ : Γ, ∀ α ∈ R, B (act σ α) = B α

/-- The map `j` on the absolute roots. -/
def scaledRoot (α : E) : E := (B α : ℝ)⁻¹ • α

/-- The corresponding coroot in the Euclidean identification with the dual. -/
def scaledCoroot (α : E) : E := (B α : ℝ) • ((2 / ⟪α, α⟫) • α)

/-- `Σ(T,B)` in the original character space. -/
def scaledRoots : Finset E := R.image (scaledRoot B)

/-- Original absolute roots selected by the integral module of II.1.8(3). -/
def selectedRoots (D : Submodule ℤ E) : Finset E :=
  R.filter fun α => scaledRoot B α ∈ D

variable [FiniteDimensional ℝ E] (a : Submodule ℝ E)

/-- Distinct nonzero restrictions of the scaled roots to a split subspace. -/
def restrictedB : Finset a := (restrictedRoots a (scaledRoots R B)).erase 0

/-- The absolute roots of `G_β`. Zero restriction is included. -/
def multipleRootsB (β : a) : Finset E :=
  R.filter fun α => ∃ n : ℤ, restrictedRoot a (scaledRoot B α) = n • β

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.AdmissibleB
#check Langlands.Stabilization.Local.Weighted.IsRootFunctionB
#check Langlands.Stabilization.Local.Weighted.restrictedB
#check Langlands.Stabilization.Local.Weighted.multipleRootsB
