import Langlands.Endoscopy.Weighted.FacetFixerChartVolumeProof
import Langlands.Endoscopy.Weighted.FacetFixerRadicalAssembly

/-! # Normalized radical measures for two facet charts -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- The two parabolics admit normalized radical measures for a common functional
and grid at the given rational position and depth. -/
theorem radicalMeasure : RadicalMeasureStatement.{i,x,y,r,u,u',w} :=
  radicalMeasure_of_fixerJacobian fixerJacobian fixerJacobian

end Langlands.Endoscopy.Weighted.Facet
