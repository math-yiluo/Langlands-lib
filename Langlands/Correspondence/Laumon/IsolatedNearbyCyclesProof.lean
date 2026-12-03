import Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReduction
import Langlands.Correspondence.Laumon.IsolatedSupportCounitSplitProof
import Langlands.Correspondence.Laumon.StrictNearbyCyclesBoundedConstructibleProof
import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeProof

/-!
# Laumon's splitting of the nearby stalk at an isolated support point

The theorem `isolatedNearbyCyclesSummand` proves `IsolatedNearbyCyclesSummandStatement` by
applying the compactification reduction to adic proper exchange, constructibility of strict-chart
nearby cycles, and splitting of the proper counit at the isolated point.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- Laumon (1987), Lemme (2.5.3.2), on the strict charts with `ℚ̄_ℓ` coefficients. -/
theorem isolatedNearbyCyclesSummand : IsolatedNearbyCyclesSummandStatement.{u} :=
  isolatedNearbyCyclesSummandReduction vanishingCyclesAdicProperExchange
    strictNearbyCyclesBoundedConstructible isolatedSupportCounitSplit

end Langlands.Henniart.Laumon
