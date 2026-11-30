import Langlands.Representation.Exponents.LeviCuspidalEmbeddingProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof
import Langlands.Representation.Exponents.LeviSupercuspidalSameLeviFullReduction

/-! # The same-Levi corollary for represented supercuspidal induction -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VI.5.4, Corollary, for actual rational parabolics sharing a Levi. -/
theorem leviSupercuspidalInductionSameLevi :
    LeviSupercuspidalInductionSameLeviStatement.{u, v} :=
  leviSupercuspidalSameLevi_of_association_embedding
    leviSupercuspidalInductionAssociation.{u, v}
    leviSupercuspidalInductionAssociation.{u, max u v}
    leviCuspidalEmbedding

end Langlands.Aubert.General.RepresentedParabolic
