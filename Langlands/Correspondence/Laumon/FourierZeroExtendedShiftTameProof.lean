import Langlands.Correspondence.Laumon.InfiniteFourierGmSingularPointsProof
import Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingProof
import Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameReduction
import Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromy
import Langlands.Correspondence.Laumon.LocalFourierZeroInfinityGlobalStalkProof

/-!
# Tameness of the first transform at infinity

Proof of `FourierZeroExtendedShiftTameStatement` (Laumon (1987), (2.5.5)): the implication
`fourierZeroExtendedShiftTameReduction` of
`Langlands.Correspondence.Laumon.FourierZeroExtendedShiftTameReduction` applied to proofs of its
six premises. The fifth premise, `LocalFourierTameVanishingStatement`, is the term
`localFourierTameVanishingAssembly localFourierExact localFourierConcentration
tameLocalFourierConstantExtension localFourierTameCharacter traitSpecializationTriangleExists
localFourierBaseLineTensor` (module `Langlands.Correspondence.Laumon.LocalTameFourierAssembly`);
the sixth is `localFourierInfinityInfinityVanishing` of
`Langlands.Correspondence.Laumon.LocalFourierInfinityInfinityVanishingProof`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Tameness of the first transform at infinity** (Laumon (1987), (2.5.5)): for a nontrivial
`ψ` and a lisse sheaf `F` on `𝔾_m`, tame at the origin, whose restriction to `η_∞'` has all
slopes `< 1`, the restriction `𝓗⁻¹(𝓕ψ(j_!F[1]))|η_∞` is tame
(`FourierZeroExtendedShiftTameStatement`); from `fourierZeroExtendedShiftTameReduction` and the
proofs of its premises. -/
theorem fourierZeroExtendedShiftTame : FourierZeroExtendedShiftTameStatement.{u} :=
  fourierZeroExtendedShiftTameReduction infiniteFourierTargetMonodromy
    infiniteFourierGmSingularPoints localFourierZeroInfinityGlobalStalk
    localFourierChartComparison_proof
    (localFourierTameVanishingAssembly localFourierExact localFourierConcentration
      tameLocalFourierConstantExtension localFourierTameCharacter
      traitSpecializationTriangleExists localFourierBaseLineTensor)
    localFourierInfinityInfinityVanishing

end Langlands.Henniart.Laumon
