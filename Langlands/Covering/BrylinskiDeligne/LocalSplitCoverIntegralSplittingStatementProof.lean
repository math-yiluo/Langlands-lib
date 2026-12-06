import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverIntegralSplittingProof
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverIntegralProof

/-!
# Proof of `IntegralSplittingStatement`

The integral root splitting theorem supplies the input to the construction of
a splitting from a compatible character of the integral torus.
-/

set_option autoImplicit false

universe u v

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

/-- In the tame case the splittings over the integral subgroup correspond
bijectively to the compatible characters of the integral torus. -/
theorem integralSplittingStatement : IntegralSplittingStatement.{u, v} :=
  integralSplittingStatement_of_integralRootSplitting integralRootSplitting

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
