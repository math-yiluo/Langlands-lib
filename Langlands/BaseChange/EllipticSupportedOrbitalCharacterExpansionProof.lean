import Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionReduction
import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransferProof

namespace Langlands.BaseChange

/-- The weighted orbital integral of an elliptically supported test function is a finite
linear combination of conjugated discrete-series characters with the prescribed
central character. -/
theorem ellipticSupportedOrbitalCharacterExpansion.{u, uV} :
    EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV} :=
  ellipticSupportedOrbitalCharacterExpansion_of_unitaryDivisionTransfer.{u, uV, 0}
    JacquetLanglands.unitaryDivisionTransferExistence.{u, uV, 0}

end Langlands.BaseChange
