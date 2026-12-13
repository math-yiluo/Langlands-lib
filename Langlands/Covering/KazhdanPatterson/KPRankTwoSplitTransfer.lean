import Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransfer

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

/-- Local transfer near distinct split eigenvalues with equal powers. -/
def KPRankTwoSplitTransferStatement : Prop :=
  KPRankTwoTransferOn fun _ _ n p => p.2 ≠ 0 ∧ IsSquare p.2 ∧ kpRankTwoSlope n p = 0

end Langlands.KazhdanPatterson
