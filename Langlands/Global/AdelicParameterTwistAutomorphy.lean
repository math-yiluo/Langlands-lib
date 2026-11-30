import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFinite

/-! # Automorphy of twists on a standard parabolic quotient -/

universe u

namespace Langlands.Global

/-- Twisting an automorphic form on `U_I(𝔸) M_I(F) \ G(𝔸)` by the Iwasawa height power
preserves automorphy (Bernstein–Lapid §2.2). -/
theorem parameterTwistAutomorphy : ParameterTwistAutomorphyStatement.{u} :=
  parameterTwistAutomorphyReduction.{u} parameterTwistCenterFinite.{u}

end Langlands.Global
