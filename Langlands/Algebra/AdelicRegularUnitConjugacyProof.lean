import Langlands.Algebra.AdelicRegularUnitConjugacy
import Langlands.Algebra.AdelicConjugacySplitChart
import Langlands.Algebra.SplitChartRegularity

/-! # Proof of local conjugacy to a regular rational algebra unit -/

namespace Langlands.CentralSimple

/-- Local conjugacy to a regular rational element patches to adelic
conjugacy in a finite-dimensional algebra. -/
theorem adelicRegularUnitConjugacy (F A : Type) [Field F] [NumberField F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] : AdelicRegularUnitConjugacy F A := by
  intro E _ _ _ n e a z p hp ha hc hl
  exact isConj_adelic_of_local_isConj e a z
    (separable_charpoly_of_splittingChart e a.val p hp ha hc) hl

end Langlands.CentralSimple
