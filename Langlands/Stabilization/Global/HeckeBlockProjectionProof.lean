import Langlands.Stabilization.Global.HeckeBlockProjection

/-! # Stable product sums over transferred classes -/

namespace Langlands.Stabilization.Global
open HeckeBlockProjection

/-- Project the total sum onto each transferred class, then apply the proper
product criterion to obtain factorization and conditional vanishing. -/
theorem heckeBlockProjection : HeckeBlockProjectionStatement := by
  intro F _ _ K _ _ _ A N Z Y P R t σ H q L U W B hExpansion hTotal hDisplays
  refine ⟨hDisplays.fibre hTotal hExpansion, ?_⟩
  intro hPair hOpposite ht
  have hProducts := hDisplays.products hTotal hExpansion hPair
  refine ⟨hProducts.factors hOpposite ht, ?_⟩
  intro hBelow hSeparates c hOutside
  exact hProducts.vanish hOpposite ht hBelow hSeparates hOutside

end Langlands.Stabilization.Global
