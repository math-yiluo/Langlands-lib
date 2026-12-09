import Langlands.AbelianScheme.PotentialSemistableReductionFromRaynaud
import Langlands.AbelianScheme.NeronModelExistence
import Langlands.AbelianScheme.RaynaudSemiabelianCriterionProof

/-! # Potential semistable reduction of abelian varieties

An abelian variety over the fraction field of a discrete valuation ring acquires semiabelian
reduction over a finite extension of discrete valuation rings (Bosch, Lütkebohmert and Raynaud,
*Néron Models*, §7.4, Theorem 1). The proof applies `potentialSemistableReductionFromRaynaud`
to the existence of Néron models and to Raynaud's criterion. -/

universe u

namespace Langlands.AbelianScheme

/-- The potential semistable reduction theorem for abelian varieties (Bosch, Lütkebohmert and
Raynaud, *Néron Models*, §7.4, Theorem 1). -/
theorem potentialSemistableReduction : PotentialSemistableReductionStatement.{u} :=
  potentialSemistableReductionFromRaynaud neronModelExistence raynaudSemiabelianCriterion

end Langlands.AbelianScheme
