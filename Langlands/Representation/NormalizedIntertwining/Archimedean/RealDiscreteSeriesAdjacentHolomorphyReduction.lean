import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesAdjacentHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphy

/-!
# Reduction of real adjacent exchange in the open unit strip

The normalized cocycle and the tempered inversion cone imply holomorphy of
an adjacent exchange of real discrete series in the open unit strip.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.LocalFactor.Archimedean

/-- Real discrete series exchanges in the open unit strip follow from the
real normalized cocycle and real tempered holomorphy with nonvanishing. -/
def RealDiscreteSeriesAdjacentHolomorphyReductionStatement : Prop :=
  NormalizedCocycleFor ℝ realParameterSystem →
  TemperedHolomorphyFor ℝ realParameterSystem →
  DiscreteSeriesAdjacentHolomorphyFor ℝ realParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
