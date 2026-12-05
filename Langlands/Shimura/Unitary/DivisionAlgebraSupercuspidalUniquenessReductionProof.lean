import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessReductionStatement
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityProof
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeNormalizedTraceComparisonProof
import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionProof
import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReduction
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceProof
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityProof
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityProof
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationProof

/-! # Multiplicity one and rigidity in the supercuspidal division class: proof of the reduction

`divisionAlgebraSupercuspidalUniquenessReduction` proves
`DivisionAlgebraSupercuspidalUniquenessReductionStatement` from
`divisionAlgebraSupercuspidalMultiplicityOne_of_inputs` and
`divisionAlgebraSupercuspidalRigidity_of_inputs`, with the proved Library inputs. See the paired
Markdown. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Multiplicity one and rigidity for the supercuspidal division class.** The place-level
bound, the supercuspidal coefficient trace relation and the local correspondence imply
multiplicity one and rigidity for the supercuspidal division class. -/
theorem divisionAlgebraSupercuspidalUniquenessReduction :
    DivisionAlgebraSupercuspidalUniquenessReductionStatement := fun hL hNM hJL =>
  have hfact := Langlands.TraceFormula.groupSchemeL2ExactRestrictedTraceFactorizationReduction
    Langlands.finitePlaceFactorOccurrence Langlands.infiniteFactorOccurrence
    Langlands.Hecke.integralFamilyCornerCommutativity
  ⟨divisionAlgebraSupercuspidalMultiplicityOne_of_inputs
      Langlands.TraceFormula.divisionAlgebraCuspidalRangeNormalizedTraceComparison
      Langlands.TraceFormula.generalLinearCuspidalTestSpectralExpansion hfact hL
      Langlands.Automorphic.generalLinearCanonicalCuspidalLocalGenericity
      Langlands.TraceFormula.archimedeanUnitaryCharacterSeparation
      Langlands.TraceFormula.archimedeanUnitaryTraceClass hNM hJL,
    divisionAlgebraSupercuspidalRigidity_of_inputs
      Langlands.TraceFormula.divisionAlgebraCuspidalRangeNormalizedTraceComparison
      Langlands.TraceFormula.generalLinearCuspidalTestSpectralExpansion hfact hL
      Langlands.Automorphic.generalLinearCanonicalCuspidalLocalGenericity
      Langlands.TraceFormula.archimedeanUnitaryCharacterSeparation
      Langlands.TraceFormula.archimedeanUnitaryTraceClass hNM hJL⟩

end Langlands.Shimura.HarrisClozel
