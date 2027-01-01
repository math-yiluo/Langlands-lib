import Langlands.Stabilization.Local.WeightedPadic.ContractingChartsProof
import Langlands.Stabilization.Local.WeightedPadic.InverseCharts
import Langlands.Stabilization.Local.WeightedPadic.JacquetConstituentsProof

/-! # Opposite spectral bounds on twisted Jacquet traces -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation

universe u

/-- On the two charts the ordinary Jacquet constituents satisfy the central
bounds for mutually inverse points, including the tempered equality case. -/
theorem ordinaryExponents : OrdinaryExponents.{u} :=
  contractingReduction contractingCharts

/-- The normalized twisted traces satisfy the corresponding spectral bounds. -/
theorem opposedExponents : OpposedExponents.{u} :=
  constituentReduction ordinaryExponents

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
