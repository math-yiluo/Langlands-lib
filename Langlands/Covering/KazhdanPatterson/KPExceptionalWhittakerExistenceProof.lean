import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCompletionProof

namespace Langlands.KazhdanPatterson

universe u

/-- Kazhdan–Patterson, Corollary II.2.6. In every residue characteristic, a positive
orbit count gives a nonzero Whittaker functional on the exceptional representation.
An orbit count of one gives uniqueness up to scalars. -/
theorem kpExceptionalWhittakerExistence : KPExceptionalWhittakerExistenceStatement.{u} :=
  kpExceptionalWhittakerExistence_of_completion kpExceptionalWhittakerExistenceCompletion.{u}

end Langlands.KazhdanPatterson
