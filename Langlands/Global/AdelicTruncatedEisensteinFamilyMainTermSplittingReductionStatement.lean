import Langlands.Global.AdelicEisensteinGenericConstantTermPartsStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationStatement
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableStatement
import Langlands.Global.AdelicEisensteinRegularizedPairingVanishingStatement
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingStatement

/-! # Reduction statement for the splitting of the main term -/

set_option autoImplicit false

namespace Langlands.Global

/-- The constant-term splitting and exponent bounds, regularized integral properties,
and vanishing for the relative Eisenstein pairs imply the main-term splitting in
general position. -/
def LocalTruncatedEisensteinFamilyMainTermSplittingReductionStatement : Prop :=
  EisensteinGenericConstantTermPartsStatement →
  RegularizedTruncatedInnerProductBasicStatement →
  RegularizedTruncatedInnerProductFactorizationStatement →
  LeviRegularizedTruncatedInnerProductSquareIntegrableStatement →
  EisensteinRegularizedPairingVanishingStatement →
  LocalTruncatedEisensteinFamilyMainTermSplittingStatement

end Langlands.Global
