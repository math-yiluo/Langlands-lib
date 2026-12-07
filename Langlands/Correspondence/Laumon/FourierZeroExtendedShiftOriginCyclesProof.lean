import Langlands.Correspondence.Laumon.FourierOriginCyclesReductionProof
import Langlands.Correspondence.Laumon.FourierOriginVanishingCyclesProof
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroNaturalStalkProof

/-!
# The vanishing cycles at the origin of the transform of `j_!F[1]`

This module proves `FourierZeroExtendedShiftOriginCyclesStatement` (Laumon 1987, (2.3.2) and
Proposition (2.3.2.1) (iii) with Lemme (2.4.2.1) (ii), as used in (2.5.6) with the two lines
exchanged): the vanishing cycles at the origin of `𝓕ψ(j_!F[1])` lift the local Fourier
transform `F^(∞',0)` naturally in the lisse sheaf `F` on `𝔾_m`. It applies the implication
`fourierZeroExtendedShiftOriginCyclesReduction` to `fourierOriginVanishingCycles` (the natural
form of (2.3.2) and (2.3.2.1) (iii) at the origin) and `localFourierInfinityZeroNaturalStalk`
(the natural stalk form of (2.4.2.1) (ii)).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The vanishing cycles at the origin of `𝓕ψ(j_!F[1])` lift `F^(∞',0)`** (Laumon (1987),
(2.3.2) and Proposition (2.3.2.1) (iii), printed pp. 159–160, with Lemme (2.4.2.1) (ii), printed
p. 162, as used in (2.5.6), printed p. 169, with the two lines exchanged). -/
theorem fourierZeroExtendedShiftOriginCycles : FourierZeroExtendedShiftOriginCyclesStatement.{u} :=
  fourierZeroExtendedShiftOriginCyclesReduction fourierOriginVanishingCycles.{u, u + 2, u + 1}
    localFourierInfinityZeroNaturalStalk

end Langlands.Henniart.Laumon
