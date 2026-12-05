import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingReduction
import Langlands.Global.AdelicEisensteinGenericConstantTermPartsProof
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicProof
import Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationProof
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableProof
import Langlands.Global.AdelicEisensteinRegularizedPairingVanishingProof

/-! # Main-term splitting for truncated Eisenstein families -/

set_option autoImplicit false

namespace Langlands.Global

/-- The splitting `E_Q = M_Q + ℰ_Q` of the constant terms of two truncated Eisenstein families in
general position, the exponents of the cross pairs and `J_1(T, 0) = M(T)` (Lapid 2011, §6–§7). -/
theorem localTruncatedEisensteinFamilyMainTermSplitting :
    LocalTruncatedEisensteinFamilyMainTermSplittingStatement :=
  localTruncatedEisensteinFamilyMainTermSplitting_of eisensteinGenericConstantTermParts
    regularizedTruncatedInnerProductBasic regularizedTruncatedInnerProductFactorization
    leviRegularizedTruncatedInnerProductSquareIntegrable eisensteinRegularizedPairingVanishing

end Langlands.Global
