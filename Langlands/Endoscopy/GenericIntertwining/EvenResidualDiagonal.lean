import Langlands.Endoscopy.GenericIntertwining.ClassicalResidualDiagonal

/-! # Reciprocal labelling with a distinguished pair of even orthogonal axes -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Parameter ArtinBlocks
open scoped Classical

/-- A residual block of determinant minus one has a signed diagonal.
The chosen positive axis gets the sign and its opposite gets the entry one. -/
def EvenResidualDiagonalStatement : Prop :=
  ∀ {m n : ℕ} (A : ComplexGL m), A.val.det = -1 → A.val.charpoly = A.inv.charpoly →
  ∀ s : Finset (Lattice n), s.card = m → 0 ∉ s → (∀ b ∈ s, -b ∈ s) →
  ∀ a ∈ s, ∃ t : Lattice n → ℂˣ, t a = 1 ∧ (∀ b, t (-b) = (t b)⁻¹) ∧
    IndexedDiagonal A (fun i : ↥s => (t i.val : ℂ) * (if i.val = a then -1 else 1))

end Langlands.Endoscopy.GenericIntertwining
