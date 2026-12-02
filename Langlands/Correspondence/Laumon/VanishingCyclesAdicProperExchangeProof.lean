import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReduction
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeProof

/-!
# Proper exchange of vanishing cycles with integral and rational `ℓ`-adic coefficients

This module proves `VanishingCyclesAdicProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`): the proper exchange of the vanishing-cycles
triangles on strict charts at derived complete bounded constructible `𝒪_L`-complexes and at
bounded constructible `ℚ̄_ℓ`-complexes, and the reductions modulo `ℓⁿ` and rationalizations of an
integral proper exchange.

It applies the reduction `vanishingCyclesAdicProperExchangeReduction` (module
`Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReduction`) to the proper
exchange with arbitrary coefficients, `vanishingCyclesProperExchange` (module
`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeProof`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- Proper exchange of the vanishing-cycles triangles on strict charts with integral and rational
`ℓ`-adic coefficients (`VanishingCyclesAdicProperExchangeStatement`). -/
theorem vanishingCyclesAdicProperExchange : VanishingCyclesAdicProperExchangeStatement.{u} :=
  vanishingCyclesAdicProperExchangeReduction vanishingCyclesProperExchange

end Langlands.Henniart.Laumon
