import Langlands.Correspondence.Laumon.FourierFiniteCycleRankReduction
import Langlands.Correspondence.Laumon.FourierFiniteSpecialStalk
import Langlands.Correspondence.Laumon.FourierFiniteNearbyStalk

/-!
# The inputs to the finite-target Fourier rank formulas

The special and nearby stalk computations identify the first two vertices of the
specialization sequence. The rank formulas then follow from the finite Fourier
vanishing-cycle comparison and the Fourier local rank formulas.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The vanishing-cycle comparison and local rank formulas imply the finite-target
vanishing-cycle rank formulas. -/
def FourierFiniteCycleRankInputsStatement : Prop :=
  FourierFiniteVanishingCyclesStatement.{u} →
    FourierLocalRankStatement.{u} →
    FourierFiniteCycleRankStatement.{u}

theorem fourierFiniteCycleRank_of_inputs : FourierFiniteCycleRankInputsStatement.{u} :=
  fun hVanishing hRank ↦
    fourierFiniteCycleRankReduction hVanishing hRank finiteTargetSpecialStalk finiteTargetNearbyStalk

end Langlands.Henniart.Laumon
