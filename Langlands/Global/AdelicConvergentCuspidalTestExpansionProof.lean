import Langlands.Global.CuspidalTestExpansion.Reduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionProof
import Langlands.Global.AdelicLeviCuspFormRapidDecayProof

/-! # The convergent scalar cuspidal test expansion (Bernstein–Lapid (6.20)) -/

universe u

namespace Langlands.Global

/-- The convergent scalar cuspidal test expansion follows from constant-term automorphy,
the unnormalized exponent decomposition on parabolic quotients, and Levi cusp-form rapid decay. -/
theorem convergentCuspidalTestExpansion : ConvergentCuspidalTestExpansionStatement.{u} :=
  convergentCuspidalTestExpansionReduction.{u}
    constantTermAutomorphy automorphicExponentDecomposition leviCuspFormRapidDecay

end Langlands.Global
