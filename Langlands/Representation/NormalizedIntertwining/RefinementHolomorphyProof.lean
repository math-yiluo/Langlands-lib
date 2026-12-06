import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPointProof
import Langlands.Representation.NormalizedIntertwining.RefinementHolomorphyReduction

/-! # Holomorphy and nonvanishing through block refinement -/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The refinement step in Mœglin–Waldspurger, Proposition I.10. -/
theorem refinementHolomorphy : RefinementHolomorphyStatement.{uF, uV} :=
  refinementHolomorphy_of_pointwise refinedIntertwiningAtPoint

end Langlands.NormalizedIntertwining
