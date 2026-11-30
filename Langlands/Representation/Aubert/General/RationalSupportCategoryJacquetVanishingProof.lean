import Langlands.Representation.Aubert.General.RationalJacquetVanishingFromDynamicCompactness
import Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationProof
import Langlands.BruhatTits.Parabolic.QuotientCompactProof

/-! # Full smooth Jacquet vanishing outside the actual support: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Renard, Propositions VI.5.3 (i) and VI.7.3, on the actual standard
rational-point families: if no standard `J ⊆ K` has a rational point `n` with
`rootAssociation i ν hN hZ I J n` and `x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I`
for all `x`, then the actual normalized Jacquet module along the standard
parabolic indexed by `K` of every smooth member of the actual support category
of `I` is a subsingleton. The conditional assembly from dynamic quotient
compactness and association of cuspidal data is applied to the proofs of these
two statements. -/
theorem rationalSupportCategoryJacquetVanishing :
    RationalSupportCategoryJacquetVanishingStatement.{u, v} :=
  rationalSupportCategoryJacquetVanishing_of_dynamicCompact_and_association.{u, v}
    Langlands.BruhatTits.dynamicParabolicQuotientCompact.{u}
    rationalCuspidalSupportAssociation.{u, v}

end Langlands.Aubert.General.RationalPointFamily
