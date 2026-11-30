import Langlands.Representation.Exponents.LeviCuspidalSupportSurjectiveReduction
import Langlands.Representation.Exponents.LeviInductionFiniteLengthReduction
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityProof
import Langlands.Representation.Exponents.RepresentedSupercuspidalSubquotientRealizationProof

/-! # The cuspidal support map is surjective with finite fibres (Renard VI.7.1): proof -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VI.7.1, Proposition, in the form proved in the source, for represented
parabolics: for an actual rational parabolic `P = MN` and an irreducible supercuspidal
smooth representation `ρ` of `M(F)`, some irreducible `π` of `G(F)` has a surjective
intertwiner `r_P^G π → ρ`, and finitely many irreducible representations of `G(F)` represent
every irreducible `π` with `ρ` a subquotient of `r_P^G π`. The finite-length input
(Renard VI.6.2) is obtained from `leviInductionFiniteLength_reduction`. -/
theorem leviCuspidalSupportSurjective : LeviCuspidalSupportSurjectiveStatement.{u, v} :=
  leviCuspidalSupportSurjective_reduction
    (leviInductionFiniteLength_reduction leviCuspidalEmbedding
      leviSupercuspidalInductionAssociation)
    rationalPointsFiniteLengthAdmissible arbitraryParabolicJacquetAdmissibility
    representedSupercuspidalSubquotientRealization

end Langlands.Aubert.General.RepresentedParabolic
