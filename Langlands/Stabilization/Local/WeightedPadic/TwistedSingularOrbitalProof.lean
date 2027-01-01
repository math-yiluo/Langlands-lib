import Langlands.Stabilization.Local.WeightedPadic.SingularOrbitalReductionProof
import Langlands.Stabilization.Local.WeightedPadic.AdjointNullHomogeneityProof
import Langlands.Stabilization.Local.WeightedPadic.AdjointOffNullProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedOrbitMassProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedRegularSliceProof

/-! # Convergence and regular-kernel vanishing for singular twisted orbital integrals -/

namespace Langlands.Stabilization.Local.WeightedPadic

/-- Singular twisted orbital integrals converge and vanish on the regular kernel. -/
theorem twistedSingularOrbital : TwistedSingularOrbitalStatement :=
  singularOrbitalReduction adjointNullHomogeneity adjointOffNull twistedOrbitMass twistedRegularSlice

end Langlands.Stabilization.Local.WeightedPadic
