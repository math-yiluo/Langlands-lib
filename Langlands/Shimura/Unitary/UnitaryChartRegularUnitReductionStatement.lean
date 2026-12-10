import Langlands.BaseChange.Unitary.RegularUnitFundamentalLemmaStatement
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemma

/-! # Reduction of the regular unit fundamental lemma on unitary charts -/

namespace Langlands.Shimura.UnitaryFundamentalLemma

/-- The local regular unit fundamental lemma implies the regular unit fundamental lemma
on unramified charts of central simple unitary data. -/
def UnitaryChartRegularUnitReduction : Prop :=
  Langlands.BaseChange.Unitary.UnramifiedUnitaryRegularUnitFundamentalLemma.{0, 0} →
    UnitaryRegularUnitFundamentalLemma

end Langlands.Shimura.UnitaryFundamentalLemma
