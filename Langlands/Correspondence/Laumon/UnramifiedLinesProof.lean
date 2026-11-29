import Langlands.Correspondence.Laumon.UnramifiedLinesReduction
import Langlands.Correspondence.Laumon.FieldMonodromy.FiniteEtale
import Langlands.Correspondence.Laumon.CompletionRamificationProof

/-!
# Unramified line monodromy
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The lisse line of an unramified character has the prescribed geometric Frobenius,
pullback monodromy at every end, and scalar formula on the local Weil group. -/
theorem unramifiedLineMonodromy : UnramifiedLineMonodromyStatement.{u} :=
  unramifiedLineMonodromy_of_comparisons.{u}
    finiteEtaleFieldMonodromy.{u} henselianCompletionRamification.{u}

end Langlands.Henniart.Laumon
