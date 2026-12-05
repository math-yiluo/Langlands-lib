import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassPlaceLevelReduction
import Langlands.Automorphic.DivisionMemberGammaExistsProof
import Langlands.Automorphic.DivisionMemberGammaLevelProof
import Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonProof
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelReduction
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityProof
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityProof
import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentityReduction
import Langlands.JacquetLanglands.TransferInputs.UnitaryDivisionSmallReduction
import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonProof
import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionProof
import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationProof

namespace Langlands.JacquetLanglands

open Automorphic.DivisionHeckeClass

/-- Every irreducible admissible division-unit representation with unitary scalar
character has an inverse Jacquet–Langlands transfer. -/
theorem unitaryDivisionTransferExistence.{u, uV, uW} :
    UnitaryDivisionTransferExistenceStatement.{u, uV, uW} := by
  have hLevel : DivisionOutsideComponentsPlaceLevelStatement :=
    divisionOutsideComponentsPlaceLevel_of_gamma divisionMemberGammaExists
      divisionMemberGammaLevel divisionOutsideComponentsGammaComparison
  have hTwoPlace : DivisionTwoPlaceIdentityStatement.{0, 0, 0} :=
    divisionTwoPlaceIdentityReduction.{0, 0, 0}
      TraceFormula.divisionAlgebraCuspidalProductTraceComparison
      TraceFormula.generalLinearCuspidalTestSpectralExpansion
      TraceFormula.groupSchemeL2ExactRestrictedTraceFactorization
      (divisionAlgebraRelativeHeckeClassPlaceLevelReduction hLevel)
      Automorphic.generalLinearCanonicalCuspidalLocalGenericity
  exact unitaryDivisionTransferExistence_of_smallInputs hTwoPlace
    divisionEllipticOrthogonality.{0, 0}

end Langlands.JacquetLanglands
