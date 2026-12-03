import Langlands.Correspondence.Laumon.TorsionCompactCohomologyFiniteLowerStar
import Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction
import Langlands.Correspondence.Laumon.TorsionGenericModuleFiniteLowerStarProof
import Langlands.Correspondence.Laumon.TorsionGenericRankFiniteLowerStar
import Langlands.Correspondence.Laumon.TorsionInducedCompletionSwanProof
import Langlands.Correspondence.Laumon.TorsionOpenCurveRiemannHurwitzProof

universe u

namespace Langlands.Henniart.Laumon

/-- The torsion Euler–Poincaré formula is equivalent for a sheaf on the cover and its finite
direct image on the base, as in Raynaud, Bourbaki exposé 286, §4, Lemme 1. -/
theorem torsionFinitePushforward : TorsionFinitePushforwardStatement.{u} :=
  torsionFinitePushforwardReduction
    ⟨torsionCompactCohomologyFiniteLowerStar, torsionGenericRankFiniteLowerStar,
      torsionOpenCurveRiemannHurwitz,
      torsionPointSwanFiniteLowerStarReduction torsionGenericModuleFiniteLowerStar
        torsionInducedCompletionSwan.{u, u + 1}⟩

end Langlands.Henniart.Laumon
