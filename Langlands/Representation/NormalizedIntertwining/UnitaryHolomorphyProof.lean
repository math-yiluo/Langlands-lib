import Langlands.Representation.NormalizedIntertwining.UnitaryHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.RefinementHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehBlockHolomorphyProof

/-! # Holomorphy and nonvanishing of normalized intertwining operators for unitary blocks -/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Holomorphy and nonvanishing of normalized intertwining operators for unitary blocks
(Mœglin–Waldspurger, Proposition I.10). -/
theorem unitaryHolomorphy : UnitaryHolomorphyStatement.{uF, uV} :=
  unitaryHolomorphy_of_spehBlock_refinement spehBlockHolomorphy refinementHolomorphy

end Langlands.NormalizedIntertwining
