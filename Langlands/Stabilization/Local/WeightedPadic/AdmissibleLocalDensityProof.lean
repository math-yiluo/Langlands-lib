import Langlands.Stabilization.Local.WeightedPadic.LocalDensityDescentProof
import Langlands.Endoscopy.Generic.SemisimpleTwistedChartProof
import Langlands.Endoscopy.LieTrace.ConicGermDensityProof

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion

/-- A scalar-equivariant distribution satisfying the convolution kernel condition
has a local integrable density at every semisimple point. -/
theorem admissibleLocalDensity : AdmissibleLocalDensity :=
  localDensityDescent Endoscopy.Generic.semisimpleTwistedChart Endoscopy.LieTrace.conicGermDensity

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
