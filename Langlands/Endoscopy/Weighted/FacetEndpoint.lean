import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Module.Rat

/-! # Upper endpoints in rational facet coordinates -/

namespace Langlands.Endoscopy.Weighted.Facet

/-- Membership in the depth grid with denominator `e`. -/
def OnGrid (e : ℕ) (x : ℚ) : Prop := ∃ n : ℤ, x * e = n

/-- Every grid wall through `x` still contains `y`. Each other wall can
be reached from `x` at `y`, but cannot be crossed. -/
def CutClosure (e : ℕ) (x y : ℚ) : Prop :=
  ∀ z, OnGrid e z → (z ≤ x → z ≤ y) ∧ (x ≤ z → y ≤ z)

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The closed cell cut out by the split valuation walls at `x`. -/
def CellClosure (A : ι → V →ₗ[ℚ] ℚ) (e : ℕ) (x y : V) : Prop :=
  ∀ i, CutClosure e (A i x) (A i y)

/-- Mutual incidence records the same signs, including equalities, at every wall. -/
def SameCell (A : ι → V →ₗ[ℚ] ℚ) (e : ℕ) (x y : V) : Prop :=
  CellClosure A e x y ∧ CellClosure A e y x

/-- At a vertex modulo the common kernel, the active walls determine every cut. -/
def IsVertex (A : ι → V →ₗ[ℚ] ℚ) (e : ℕ) (y : V) : Prop :=
  ∀ w : V, (∀ i, OnGrid e (A i y) → A i w = 0) → ∀ i, A i w = 0

theorem CutClosure.refl (e : ℕ) (x : ℚ) : CutClosure e x x := fun _ _ => ⟨id, id⟩

theorem CellClosure.refl (A : ι → V →ₗ[ℚ] ℚ) (e : ℕ) (x : V) :
    CellClosure A e x x := fun _ => CutClosure.refl _ _

/-- A common grid for upper endpoints, uniform over splitting denominators.
The maximum occurs at a vertex and is approached inside the cell. -/
def EndpointGridStatement : Prop :=
  ∀ {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℚ V]
    (A : ι → V →ₗ[ℚ] ℚ) (t : ι), ∃ N : ℕ, 0 < N ∧
    ∀ (e : ℕ), 0 < e → ∀ x : V,
      ∃ y : V, CellClosure A e x y ∧ IsVertex A e y ∧ OnGrid (N * e) (A t y) ∧
        (∀ z, CellClosure A e x z → A t z ≤ A t y) ∧
        ∀ b : ℚ, b < A t y → ∃ w, SameCell A e x w ∧ b < A t w

end Langlands.Endoscopy.Weighted.Facet
