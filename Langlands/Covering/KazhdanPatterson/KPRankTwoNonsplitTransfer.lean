import Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransfer

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

/-- Local transfer near nonsplit pairs whose eigenvalues have equal powers. -/
def KPRankTwoNonsplitTransferStatement : Prop :=
  KPRankTwoTransferOn fun _ _ n p => ¬ IsSquare p.2 ∧ kpRankTwoSlope n p = 0

end Langlands.KazhdanPatterson
