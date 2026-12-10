import Langlands.BaseChange.Unitary.RegularUnitFundamentalLemma
import Langlands.Shimura.Unitary.UnitaryChartRegularUnitReduction

/-! # The regular unit fundamental lemma on unramified unitary charts -/

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

/-- The regular unit fundamental lemma on every unramified chart. -/
theorem unitaryRegularUnitFundamentalLemma : UnitaryRegularUnitFundamentalLemma :=
  unitaryRegularUnitFundamentalLemma_of_core BaseChange.Unitary.unramifiedUnitaryRegularUnitFundamentalLemma

end Langlands.Shimura.UnitaryFundamentalLemma
