import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferReductionStatement
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferCore
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeNormalizedTraceComparisonProof
import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionProof
import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReduction
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceProof
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityProof
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityProof
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationProof

/-! # Transfer to `GL_{r+1}` of the supercuspidal division class: proof of the reduction

`divisionAlgebraSupercuspidalInverseTransferReduction` proves
`DivisionAlgebraSupercuspidalInverseTransferReductionStatement` from
`divisionAlgebraSupercuspidalInverseTransfer_of_inputs`, with the proved Library inputs. See the
paired Markdown. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Transfer to `GL_{r+1}` of the supercuspidal division class.** The place-level bound, the
supercuspidal coefficient trace relation and the local correspondence imply the transfer to
`GL_{r+1}` of every closed irreducible summand of the supercuspidal division class. -/
theorem divisionAlgebraSupercuspidalInverseTransferReduction :
    DivisionAlgebraSupercuspidalInverseTransferReductionStatement := fun hL hNM hJL =>
  divisionAlgebraSupercuspidalInverseTransfer_of_inputs
    Langlands.TraceFormula.divisionAlgebraCuspidalRangeNormalizedTraceComparison
    Langlands.TraceFormula.generalLinearCuspidalTestSpectralExpansion
    (Langlands.TraceFormula.groupSchemeL2ExactRestrictedTraceFactorizationReduction
      Langlands.finitePlaceFactorOccurrence Langlands.infiniteFactorOccurrence
      Langlands.Hecke.integralFamilyCornerCommutativity) hL
    Langlands.Automorphic.generalLinearCanonicalCuspidalLocalGenericity
    Langlands.TraceFormula.archimedeanUnitaryCharacterSeparation
    Langlands.TraceFormula.archimedeanUnitaryTraceClass hNM hJL

end Langlands.Shimura.HarrisClozel
