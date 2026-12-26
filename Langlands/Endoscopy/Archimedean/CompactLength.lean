import Langlands.Endoscopy.Archimedean.InducedTypes

/-! # Numbering compact types for the spectral support filtration -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v

/-- A second countable compact subgroup admits a proper length that numbers
its irreducible types up to equivalence. -/
def CompactLengthStatement : Prop :=
  ∀ (A : Tests.{u,v}) [SecondCountableTopology A.K],
    ∃ L : TypeLength A, (∀ τ, ∃ n : ℕ, L.size τ = n) ∧
      ∀ τ σ, L.size τ = L.size σ ↔ Nonempty (τ.rep.Equiv σ.rep)

end Langlands.Endoscopy.Archimedean.CompactTransfer
