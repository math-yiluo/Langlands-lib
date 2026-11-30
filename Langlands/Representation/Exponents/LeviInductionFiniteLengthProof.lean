import Langlands.Representation.Exponents.LeviInductionFiniteLengthReduction
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # Normalized parabolic induction preserves finite length (Renard VI.6.2): proof -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VI.6.2 for represented parabolics: for every actual rational parabolic `P = MN`
of a connected reductive group over a nonarchimedean local field, the normalized induction
`i_P^G` sends smooth representations of `M(F)` of finite length to smooth representations
of `G(F)` of finite length. -/
theorem leviInductionFiniteLength : LeviInductionFiniteLengthStatement.{u, v} :=
  leviInductionFiniteLength_reduction leviCuspidalEmbedding
    leviSupercuspidalInductionAssociation

end Langlands.Aubert.General.RepresentedParabolic
