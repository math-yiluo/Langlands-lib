import Langlands.Global.Factors.CuspidalPairPartialGammaEquationTCProof
import Langlands.Global.Factors.CuspidalPairPartialGammaTCReduction

/-! # Completion of the partial pair equation over totally complex fields -/

universe u uQ

namespace Langlands.Global

/-- Restore the finite local factors for each admissible omission over a totally
complex field. -/
theorem cuspidalPairCompletedEquationTC : CuspidalPairCompletedEquationTCStatement.{u, uQ} :=
  cuspidalPairPartialGammaTCReduction cuspidalPairPartialGammaEquationTC

end Langlands.Global
