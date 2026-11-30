import Langlands.Representation.Exponents.LeviCuspidalSupportAssociationReduction
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityProof
import Langlands.Representation.Exponents.RepresentedSupercuspidalSubquotientRealizationProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # Well-definedness of the cuspidal support (Renard VI.7.1, Lemma): proof -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VI.7.1, Lemma, for represented parabolics: if irreducible supercuspidal
representations `ρ₁` of `M₁(F)` and `ρ₂` of `M₂(F)` are subquotients of the normalized
Jacquet modules `r_{P₁}^G π` and `r_{P₂}^G π` of one irreducible smooth representation `π`
of `G(F)`, then the cuspidal data `(M₁, ρ₁)` and `(M₂, ρ₂)` are associated. -/
theorem leviCuspidalSupportAssociation : LeviCuspidalSupportAssociationStatement.{u, v} :=
  leviCuspidalSupportAssociation_reduction rationalPointsFiniteLengthAdmissible
    arbitraryParabolicJacquetAdmissibility representedSupercuspidalSubquotientRealization
    leviSupercuspidalInductionAssociation

end Langlands.Aubert.General.RepresentedParabolic
