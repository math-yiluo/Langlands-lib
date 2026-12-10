import Langlands.Shimura.Unitary.KottwitzRegularStableMatching
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularIdentity

/-!
# Regular stable orbital matching on the split chart family
-/

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

/-- Kottwitz's regular stable orbital matching holds on `ChartFamily.splitAbovePrime`. -/
theorem regularStableOrbitalMatchingOnSplit :
    RegularStableOrbitalMatchingOnSplitStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n Φ hΦ nfun p _ c hsplit θ j _ D B
  exact splitChartRegularStableOrbitalMatching.{u, v, w, uU}
    E K A σ n p hsplit c θ Φ hΦ nfun j D B

end Langlands.Shimura.KottwitzLocal
