import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof
import Langlands.JacquetLanglands.TransferInputs.AuxiliaryEllipticSign
import Langlands.JacquetLanglands.TransferInputs.SteinbergEllipticCharacterProof
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceDivisionGlobalizationProof
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceSmallUniverse
import Langlands.JacquetLanglands.TransferInputs.UnitaryDivisionModelTransport
import Langlands.JacquetLanglands.TransferInputs.UnitaryDivisionReduction

/-! # The inverse transfer from the small two-place comparison and elliptic orthogonality -/

noncomputable section

namespace Langlands.JacquetLanglands

universe u uV uW

/-- A two-place character identity in small universes and division-side elliptic orthogonality
imply inverse transfer in all carrier universes. -/
theorem unitaryDivisionTransferExistence_of_smallTwoPlace
    (hG : DivisionTwoPlaceIdentityStatement.{0, 0, 0})
    (horth : DivisionEllipticOrthogonalityStatement.{u, uV})
    (horth₂ : DivisionEllipticOrthogonalityStatement.{0, 0}) :
    UnitaryDivisionTransferExistenceStatement.{u, uV, uW} := by
  apply unitaryDivisionTransferExistence_of_auxiliarySign
    (divisionTwoPlaceIdentity_of_small twoPlaceDivisionGlobalization hG)
    (ellipticNormTransfer_of_divisionEllipticOrthogonality horth)
    (ellipticNormTransfer_of_divisionEllipticOrthogonality horth₂) ?_
    regularEllipticCorrespondence irreducibleDivisionUnitsFiniteDimensional
    irreducibleDivisionUnitsFiniteDimensional
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn hnpos π hπ hI β hβ hconst
  exact ellipticConstant_eq_steinbergSign_of_orthogonality horth₂
    steinbergEllipticCharacter F D hn hnpos π.representation hπ hI hβ hconst

/-- The inverse transfer in arbitrary universes follows from the two-place identity and
division elliptic orthogonality with all fields and carriers in `Type`. -/
theorem unitaryDivisionTransferExistence_of_smallInputs
    (hG : DivisionTwoPlaceIdentityStatement.{0, 0, 0})
    (horth : DivisionEllipticOrthogonalityStatement.{0, 0}) :
    UnitaryDivisionTransferExistenceStatement.{u, uV, uW} := by
  apply unitaryDivisionTransferExistence_of_small twoPlaceDivisionGlobalization
  have hO : EllipticNormTransferStatement.{0, 0, 0} :=
    ellipticNormTransfer_of_divisionEllipticOrthogonality horth
  apply unitaryDivisionTransferExistence_of_auxiliarySign hG hO hO ?_
    regularEllipticCorrespondence irreducibleDivisionUnitsFiniteDimensional
    irreducibleDivisionUnitsFiniteDimensional
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn hnpos π hπ hI β hβ hconst
  exact ellipticConstant_eq_steinbergSign_of_orthogonality horth
    steinbergEllipticCharacter F D hn hnpos π.representation hπ hI hβ hconst

end Langlands.JacquetLanglands
