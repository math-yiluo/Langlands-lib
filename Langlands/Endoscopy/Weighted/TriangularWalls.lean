import Langlands.Endoscopy.Weighted.TorusCancellation
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Denominators in triangular equations for the unipotent substitution -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
open LogGerm

universe t

variable {I ι κ J : Type} [Fintype I] {F : Type t} [Field F] [TopologicalSpace F]

/-- An expression in auxiliary coordinates of prescribed degrees. The
coefficients are Laurent in the torus and polynomial in the chart variables. -/
def generated (T : Set (Torus F I)) (δ : J → ℕ) (y : J → Torus F I → (ι → F) → F)
    (D : ℕ) (f : Torus F I → (ι → F) → F) : Prop :=
  ∃ g ∈ Submodule.span F {h : Torus F I → (ι → F) → F |
    ∃ (m k : ℕ) (j : Fin m → J) (p : Torus F I → (ι → F) → F), p ∈ space F I ι k ∧
      k + ∑ i, δ (j i) ≤ D ∧ h = fun b z => p b z * ∏ i, y (j i) b z},
    ∀ᶠ b in 𝓝[T] 1, ∀ z, f b z = g b z

/-- At stage `i`, the right hand side depends only on the preceding stages.
The scalar on the left is a product of character differences, possibly empty. -/
def Triangular (T : Set (Torus F I)) {n : ℕ} (δ : Fin n → ℕ)
    (y : Fin n → Torus F I → (ι → F) → F) : Prop :=
  ∀ i, ∃ (m : ℕ) (β : Fin m → I → ℤ),
    (∀ j, β j ≠ 0) ∧ (∀ b ∈ T, walls β b ≠ 0) ∧
    generated T (fun j : {j // j < i} => δ j.val) (fun j => y j.val) (δ i)
      (fun b z => walls β b * y i b z)

/-- A vector of outputs of a finite sequence of triangular equations. -/
def TriangularOutput (T : Set (Torus F I)) (D : ℕ)
    (w : κ → Torus F I → (ι → F) → F) : Prop :=
  ∃ (n : ℕ) (δ : Fin n → ℕ) (y : Fin n → Torus F I → (ι → F) → F),
    Triangular T δ y ∧ ∀ k, generated T δ y D (w k)

/-- Multiplicities of the character lattice are recorded in a continuous
factor with nonzero central value, even at small residue characteristic. -/
def PrimitiveWallsStatement : Prop :=
  ∀ (F : Type t) [NontriviallyNormedField F] [CharZero F] (I : Type) [Fintype I]
    (n : ℕ) (β : Fin n → I → ℤ), (∀ j, β j ≠ 0) →
    ∃ (α : Fin n → I → ℤ) (u : Torus F I → F), (∀ j, Primitive (α j)) ∧
      ContinuousAt u 1 ∧ u 1 ≠ 0 ∧ ∀ b, walls β b = u b * walls α b

/-- One primitive denominator for all components with no increase in the
specified integration degree. -/
def TriangularOutputStatement : Prop :=
  ∀ (F : Type t) [NontriviallyNormedField F] [CharZero F] (I ι κ : Type)
    [Fintype I] [Fintype ι] [Fintype κ] (T : Set (Torus F I)) (D : ℕ)
    (w : κ → Torus F I → (ι → F) → F), TriangularOutput T D w →
    ∃ (N : ℕ) (α : Fin N → I → ℤ) (u : Torus F I → F),
      (∀ j, Primitive (α j)) ∧ (∀ b ∈ T, walls α b ≠ 0) ∧
      ContinuousAt u 1 ∧ u 1 ≠ 0 ∧
      ∃ f : κ → Torus F I → (ι → F) → F, (∀ k, f k ∈ space F I ι D) ∧
        ∀ᶠ b in 𝓝[T] 1, ∀ z k, f k b z = u b * walls α b * w k b z

def TriangularWallsStatement : Prop := PrimitiveWallsStatement.{t} ∧ TriangularOutputStatement.{t}

end Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
