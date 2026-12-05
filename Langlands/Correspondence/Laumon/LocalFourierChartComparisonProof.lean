import Langlands.Correspondence.Laumon.LocalFourierChartComparisonReduction
import Langlands.Correspondence.Laumon.ChartVanishingShiftProof

/-!
# Laumon's Lemme (2.4.2.1): proof

`localFourierChartComparison_proof` proves `LocalFourierChartComparisonStatement`: the reduction
`localFourierChartComparison_of_shift` applied to the shift comparison `chartVanishingShift` of
the chosen vanishing cycles of strict charts.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Laumon's Lemme (2.4.2.1)** on each of the three pointed charts: the comparison of the local
Fourier transforms with the vanishing cycles of the global Fourier kernels. -/
theorem localFourierChartComparison_proof : LocalFourierChartComparisonStatement.{u} :=
  localFourierChartComparison_of_shift chartVanishingShift

end Langlands.Henniart.Laumon
