import Langlands.Endoscopy.Weighted.CoverHeightReduction
import Langlands.GroupScheme.IntegralModel.CoverLeviModelReduction
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelProof
import Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModelProof
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaUnramified

/-! # Actual heights on the simply connected Levi cover

This module proves `CoverHeightStatement` (Waldspurger 2009, §4.4) by combining the reduction
`coverHeightReduction` with proofs of its two inputs. See the Markdown page for the route. -/

universe u v w w'

namespace Langlands.Endoscopy.Weighted

/-- **Actual heights on the simply connected Levi cover** (Waldspurger, Math. Ann. 343 (2009),
§4.4, pp. 144 and 147). The reductive models of `L_sc ⊇ R_sc` come from
`coverLeviModelReduction` applied to `simplyConnectedCoverModel` and
`torusCentralizerTorusModel`; the Iwasawa input is `leviCocharacterIwasawa`. -/
theorem coverHeight : CoverHeightStatement.{u, v, w, w'} :=
  coverHeightReduction
    (GroupScheme.coverLeviModelReduction GroupScheme.simplyConnectedCoverModel
      GroupScheme.IntegralModel.torusCentralizerTorusModel)
    GroupScheme.leviCocharacterIwasawa

end Langlands.Endoscopy.Weighted
