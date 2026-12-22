import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals
import Langlands.Endoscopy.Classical.TitsMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Reciprocal spectral labels for a residual classical block -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Parameter ArtinBlocks

/-- A self-reciprocal spectrum of determinant one admits reciprocal labels
on any negation-stable lattice set of the required size. -/
def ClassicalResidualDiagonalStatement : Prop :=
  ∀ {m n : ℕ} (A : ComplexGL m), A.val.det = 1 → A.val.charpoly = A.inv.charpoly →
  ∀ s : Finset (Lattice n), s.card = m → (∀ a ∈ s, -a ∈ s) →
    ∃ t : Lattice n → ℂˣ, t 0 = 1 ∧ (∀ a, t (-a) = (t a)⁻¹) ∧
      IndexedDiagonal A (fun a : ↥s => (t a.val : ℂ))

end Langlands.Endoscopy.GenericIntertwining
