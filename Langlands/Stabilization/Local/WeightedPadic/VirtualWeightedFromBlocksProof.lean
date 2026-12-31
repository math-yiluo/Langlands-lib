import Langlands.Stabilization.Local.WeightedPadic.VirtualWeightedFromBlocks
import Langlands.Stabilization.Local.WeightedPadic.VirtualWeightedReductionProof
import Langlands.Stabilization.Local.WeightedPadic.SplitBlock

/-! # Trace descent using the standard integrals on fixed spaces -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v r

/-- The same-level comparison for split inclusions suffices for descent. -/
theorem virtualWeightedFromBlocks : VirtualWeightedFromBlocksStatement.{u,v,r} := by
  intro hex F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C hl ha hm J hj
  obtain ⟨hdesc, hlevel⟩ := virtualWeightedReduction C hl ha hm J hj
  exact ⟨hdesc (weightNaturality_of_split C J hj (C.splitWeightNaturality hex hl ha)), hlevel⟩

end Langlands.Stabilization.Local.WeightedPadic
