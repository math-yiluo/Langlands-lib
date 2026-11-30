import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRanks
import Langlands.Correspondence.Laumon.CohomologySheafConstructible

/-!
# Lissity at the end `∞` of the affine line

This module proves `InfinityEndLisseStatement`: for a finite field `k`, a prime `ℓ` different
from its characteristic, a bounded constructible complex `K` on the affine line `A` over `k` and
an integer `n`, the pullback `infinityEndSheaf k ℓ K n` of the cohomology sheaf `𝓗ⁿK` to the
punctured henselian trait `η_∞ = Spec (endField k)` at `∞` is lisse. The punctured trait is the
spectrum of a field and `A` is noetherian, so this is a case of
`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField`.
-/

noncomputable section

universe u

open AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- **Lissity at the end `∞`.** The pullback of every cohomology sheaf of a bounded constructible
complex on `A` to the punctured henselian trait at `∞` is lisse. -/
theorem infinityEndLisse : InfinityEndLisseStatement.{u} := by
  intro k _ _ ℓ _ _ K n
  have : IsNoetherian (affineLine k) := isNoetherian_left (fourierLine k)
  exact isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField ℓ
    (puncturedEndToLine k .infinity) K n

end Langlands.Henniart.Laumon
