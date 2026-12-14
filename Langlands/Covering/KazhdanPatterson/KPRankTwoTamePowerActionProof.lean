import Langlands.Covering.KazhdanPatterson.KPRankTwoTamePowerAction
import Langlands.Covering.KazhdanPatterson.KPRankTwoStandardAction

namespace Langlands.KazhdanPatterson

set_option maxHeartbeats 1500000 in
theorem kpRankTwoTamePowerAction : KPRankTwoTamePowerActionStatement := by
  intro F _ _ _ _ _ n _ hn hζ hn1 H hH hA σ hσ D hD ε L P
  exact fun _ _ hk he => P.hasRankTwoStandardAction H hσ hA hD hζ hn1 hH L hk he

end Langlands.KazhdanPatterson
