import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroStalkComparison
import Langlands.Correspondence.Laumon.FourierFiniteCycleRankInputs

/-!
# Infinity-to-zero local Fourier vanishing from the finite-target inputs

Laumon (1987), (2.5.4), p. 167, for the phases `(∞,0')` and `(∞',0)` follows from the
finite-target vanishing-cycle comparison (Proposition (2.3.2.1)) and the Fourier local rank
formulas (Proposition (2.3.1.1)): these give the finite-target rank formulas, and the stalk
comparison transports the vanishing at the origin to the local transform. This file proves
the implication and does not prove either premise.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The finite-target vanishing-cycle comparison and the Fourier local rank formulas imply
the infinity-to-zero local Fourier vanishing for slopes at least one. -/
def LocalFourierInfinityZeroVanishingInputsStatement : Prop :=
  FourierFiniteVanishingCyclesStatement.{u} → FourierLocalRankStatement.{u} →
    LocalFourierInfinityZeroVanishingStatement.{u}

theorem localFourierInfinityZeroVanishing_of_inputs :
    LocalFourierInfinityZeroVanishingInputsStatement.{u} :=
  fun hVanishing hRank ↦
    localFourierInfinityZeroVanishingReduction (fourierFiniteCycleRank_of_inputs hVanishing hRank)
      localFourierInfinityZeroStalkComparison

end Langlands.Henniart.Laumon
