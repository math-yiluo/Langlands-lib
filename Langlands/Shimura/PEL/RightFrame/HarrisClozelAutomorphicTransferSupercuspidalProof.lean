import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferSupercuspidalReduction
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeOccurrenceProof
import Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentSupercuspidalProof
import Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentProof
import Langlands.Shimura.Unitary.CohomologicalFinitePartConjugationProof
import Langlands.Shimura.Unitary.KottwitzFramePolynomialExistenceProof
import Langlands.Shimura.Unitary.SimilitudeRestrictionConstituentProof
import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingProof

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

/-- Clozel's similitude transfer for the Harris division datum, with a supercuspidal
component at `w`. One choice of rational models and level realizes the right-frame
matching, the fixed vector and the degree `r` cohomology. -/
theorem clozelAutomorphicSimilitudeTransferSupercuspidal :
    ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C :=
  clozelAutomorphicSimilitudeTransferSupercuspidal_of_inputs D C
    (clozelUnitaryDescentSupercuspidal D C)
    (clozelSimilitudeOccurrence D C)
    (D.cohomologicalFinitePartConjugation C) D.similitudeRestrictionConstituent
    (HarrisClozel.closedIrreducibleFiniteConstituentUniqueness ℚ D.rationalUnitaryGroupScheme)
    D.unitaryRestrictedSphericalMatching
    (KottwitzLocal.framePolynomialExistence D.toSecondKindInvolution (r + 1)
      (isCMSection_harrisCMSection E (algebraMap L F) τ₀))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
