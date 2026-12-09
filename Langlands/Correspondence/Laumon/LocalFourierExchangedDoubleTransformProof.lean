import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftProof
import Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameProof
import Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformReduction
import Langlands.Correspondence.Laumon.FourierZeroExtendedShiftOriginCyclesProof
import Langlands.Correspondence.Laumon.FourierZeroExtensionRanksProof

/-!
# The double transform of an extension computes `F^(0,∞')` of `F^(∞',0)`

Proof of `LocalFourierExchangedDoubleTransformStatement` (the exchanged analogue of Laumon
(1987), (2.5.6)): the implication `localFourierExchangedDoubleTransformReduction` of
`Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformReduction` applied to
`localFourierOriginPhaseLift` (module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftProof`,
used at the universes `u, u + 2, u + 1`), `fourierZeroExtendedShiftOriginCycles`,
`fourierZeroExtensionRanks` and `fourierZeroExtendedShiftTame` (module
`Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameProof`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The double transform of an extension computes `F^(0,∞')` of `F^(∞',0)`** (the exchanged
analogue of Laumon (1987), (2.5.6)): there is a functor `Can` from the lisse sheaves at `∞'` to
the lisse sheaves on `𝔾_m`, a section of the restriction to `η_∞'`, such that for every lisse
lift `G` of `F^(∞',0)` on the inputs with all slopes `< 1`, the functor
`W ↦ 𝓗⁻¹(FTψ(FTψ(j_!Can(W)[1])))|η_∞` lifts `F^(0,∞')` on the inputs `G(W)`
(`LocalFourierExchangedDoubleTransformStatement`); from
`localFourierExchangedDoubleTransformReduction` and the proofs of its premises. -/
theorem localFourierExchangedDoubleTransform :
    LocalFourierExchangedDoubleTransformStatement.{u} :=
  localFourierExchangedDoubleTransformReduction localFourierOriginPhaseLift
    fourierZeroExtendedShiftOriginCycles fourierZeroExtensionRanks
    fourierZeroExtendedShiftTame

end Langlands.Henniart.Laumon
