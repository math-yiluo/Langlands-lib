import Langlands.BaseChange.Unitary.UniformSimilitudeRegularFundamentalLemma
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemma

/-!
# Reduction of the regular unitary spherical identity to the relative identity
-/

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange.Unitary

/-- The uniform relative identity suffices for the spherical identity on every standard chart. -/
def UnitaryRegularSphericalFundamentalLemmaOfUniform : Prop :=
  UniformSimilitudeRegularFundamentalLemma → UnitaryRegularSphericalFundamentalLemma

end Langlands.Shimura.UnitaryFundamentalLemma
