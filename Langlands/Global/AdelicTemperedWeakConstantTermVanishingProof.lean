import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicSiegelRationalConjugateCountingProof
import Langlands.Global.AdelicTemperedWeakVanishingReduction

/-! # Vanishing from orthogonality of weak constant terms -/

namespace Langlands.Global

open Automorphic.GroupSchemeFunctions

/-- Delorme's vanishing lemma for a log-square-integrable automorphic form. -/
theorem temperedWeakConstantTermVanishing : TemperedWeakConstantTermVanishingStatement := by
  have hCenter : ParabolicLeviCenterRestrictionStatement.{0} := parabolicLeviCenterRestriction
  exact adelicTemperedWeakVanishingReduction
    (arithmeticHarishChandraFiniteness_of_leviCenterRestriction hCenter)
    hCenter siegelRationalConjugateCounting

end Langlands.Global
