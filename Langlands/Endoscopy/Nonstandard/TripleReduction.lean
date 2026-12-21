import Langlands.Endoscopy.Nonstandard.TripleTransfer
import Langlands.Ngo.Nonstandard.FundamentalLemma

/-! # From the nonstandard fundamental lemma to nonstandard transfer -/

namespace Langlands.Endoscopy.Nonstandard

/-- The reduction takes the equal-characteristic fundamental lemma as its
sole premise. Its conclusion concerns arbitrary tests in characteristic zero. -/
def TripleReductionStatement : Prop :=
  Langlands.Ngo.NonstandardStatement.{0,0,0,0,0,0} → TripleTransferStatement

end Langlands.Endoscopy.Nonstandard
