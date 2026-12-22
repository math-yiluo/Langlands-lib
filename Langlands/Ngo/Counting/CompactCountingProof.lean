import Langlands.Ngo.Counting.CompactCounting
import Langlands.Ngo.Counting.FiniteTypeTraceProof
import Langlands.Ngo.Counting.FiniteTypeLatticeProof
import Langlands.Ngo.Counting.FiniteTypeDMProof
import Langlands.Ngo.Counting.FiniteTypeTransferProof

/-! # Quotient counts and refinement from one compact support realization -/

namespace Langlands.Ngo.Counting

universe u v

/-- Given one compact support realization with finite étale pullbacks for each prime
and finite field, the same realization satisfies the four counting and refinement
conclusions of Ngô §8.1: they are the conclusions of `finiteTypeTrace`,
`finiteTypeLattice`, `finiteTypeDM` and `finiteTypeTransfer` at these data. -/
theorem compactCounting : CompactCountingStatement.{u,v} := by
  intro hR ℓ _ k _ _ _ _ _ _
  obtain ⟨E, hES, hEL, T, hTS, hTL⟩ := hR ℓ k
  exact ⟨E, T, hES, hEL, hTS, hTL, finiteTypeTrace.{u} ℓ k E hES hEL,
    finiteTypeLattice.{u,v} ℓ k E hES hEL, finiteTypeDM.{u,v} ℓ k E hES hEL,
    finiteTypeTransfer.{u} ℓ k E T hTS hTL⟩

end Langlands.Ngo.Counting
