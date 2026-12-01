import Langlands.GroupScheme.Descent.DvrSmoothEffectivityProof
import Langlands.GroupScheme.Descent.SolutionStableAffineOpens

/-! # Stable quasi-affine covers of smooth group schemes with descent data over a DVR extension -/

universe u

namespace Langlands.GroupScheme.Descent

/-- Every actual Čech descent datum on a smooth, separated group scheme of finite type along a
faithfully flat extension of discrete valuation rings admits a cover by quasi-affine (indeed
affine) open subschemes stable under the datum (BLR §6.5 Theorem 1 with §6.1 Theorem 6(b)). -/
theorem dvrSmoothStableQuasiAffineCover : DvrSmoothStableQuasiAffineCoverStatement.{u} :=
  dvrSmoothStableQuasiAffineCover_of_descent dvrSmoothGroupSchemeDescent

end Langlands.GroupScheme.Descent
