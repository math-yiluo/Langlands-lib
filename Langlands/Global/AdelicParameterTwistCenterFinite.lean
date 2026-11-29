import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction

/-! # Center finiteness of twists on a parabolic quotient -/

universe u

namespace Langlands.Global

/-- Twisting by the Iwasawa height power preserves `𝔷`-finiteness on `U_I(𝔸) \ G(𝔸)`
(Bernstein–Lapid §2.2). -/
theorem parameterTwistCenterFinite : ParameterTwistCenterFiniteStatement.{u} :=
  parameterTwistCenterFiniteReduction.{u}
    Langlands.Automorphic.GroupSchemeFunctions.parabolicLeviCenterRestriction.{u}

end Langlands.Global
