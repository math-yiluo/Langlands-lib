import Langlands.Endoscopy.CoTempered.CoTemperedHalfShift
import Langlands.Endoscopy.CoTempered.MixedMiddleFactors
import Langlands.Endoscopy.CoTempered.MixedPairInputs

/-! # Reduction of twisted holomorphy on the split middle block -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The two half-shift exchanges in both directions and the comparison
of the refined and reference normalizers suffice for the twisted value
at the origin in the proof of AGIKMS Proposition 4.5.2. -/
def MixedMiddleHolomorphyReductionStatement : Prop :=
  CoTemperedHalfShiftStatement.{u,t,l} → MixedMiddleFactorsStatement.{u,t,l} →
    MixedMiddleHolomorphyStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
