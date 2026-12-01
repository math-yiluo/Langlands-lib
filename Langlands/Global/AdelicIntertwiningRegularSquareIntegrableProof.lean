import Langlands.Global.AdelicIntertwiningAutomorphyReduction
import Langlands.Global.AdelicIntertwiningCenterIdealReduction
import Langlands.Global.AdelicIntertwiningRegularSquareIntegrableReduction
import Langlands.Global.AdelicIntertwiningSmoothSlicesProof
import Langlands.Global.AdelicIntertwiningStabilizerModulusProof
import Langlands.Global.AdelicLeviCenterTransferProof

/-! # Regular intertwining preserves square-integrable induced forms -/

namespace Langlands.Global

/-- In the regular region, the intertwining operator
`M(w, λ)φ(g) = m_Q(g)^{-wλ} ∫ φ_λ(w⁻¹ v g) dv` carries a square-integrable induced form on `P`
to a square-integrable induced form on `Q`. -/
theorem intertwiningRegularSquareIntegrable : IntertwiningRegularSquareIntegrableStatement :=
  intertwiningRegularSquareIntegrable_of_automorphy
    (intertwiningUniformAutomorphy_of_analytic
      intertwiningSmoothSlices
      (intertwiningUniformCenterIdealReduction
        leviRestrictionCenterTransfer intertwiningStabilizerModulus))

end Langlands.Global
