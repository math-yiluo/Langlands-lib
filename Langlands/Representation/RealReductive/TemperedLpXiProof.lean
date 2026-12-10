import Langlands.Representation.RealReductive.CartanShellDecay
import Langlands.Representation.RealReductive.TemperedLpXiReduction

/-! # Equivalence of the two temperedness conditions -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The `L^{2+ε}` and `Ξ` conditions agree for the representations in
`TemperedLpXiStatement`. -/
theorem temperedLpXi : TemperedLpXiStatement.{u, v, w} := by
  refine temperedLpXiReduction sphericalXiLp ?_
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR d g
  exact R.sphericalXi_inversion hR d (g : G)

end Langlands.RealReductive
