import Langlands.Endoscopy.CoTempered.MixedIrreducibleSignTraceReductionProof
import Langlands.Endoscopy.CoTempered.MixedIrreducibleTraceProof

/-! # The terminal sign for a single mixed block -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- For `ψ₀ = φ₀ ⊠ S₂`, the terminal sign relative to Arthur's action on the
swapped row is the coefficient `(-1)^{r(ψ₀)}` in the twisted character identity. -/
theorem mixedIrreducibleSign : MixedIrreducibleSignStatement.{u,t,l} :=
  mixedIrreducibleSignTraceReduction.{u,t,l} mixedIrreducibleTrace.{u,t,l}

end Langlands.Endoscopy.CoTempered
