import Langlands.Representation.Intertwining.PQRegularityAdmissibleReduction
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof

/-! # The `PQ`-regularity lemma (Renard VII.3.3): proof

The theorem `pqRegularityLemma` proves `PQRegularityLemmaStatement` by applying the
reduction `pqRegularity_admissible_reduction`, whose only premise is the admissibility of
finite-length smooth representations of the rational points of a connected reductive group,
to the theorem `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible`
(Renard VI.6.3, the direction "finite length ⇒ admissible").
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- **The `PQ`-regularity lemma** (Renard VII.3.3, Lemma). For represented parabolics
`P = MN` and `Q = MU` with the same Levi subgroup `M`, a split component `a : A ⟶ M` and a
smooth representation `σ` of `M(F)`: `PQ`-regularity is equivalent to
`I_σ + ⋂_{w̄ < 1̄} I^{Q,w̄}_σ = ℂ[A(F)]`, it makes the exponents of `σ` disjoint from those of
every graded piece below `1̄`, and for `σ` of finite length that disjointness implies
`PQ`-regularity. -/
theorem pqRegularityLemma : PQRegularityLemmaStatement.{u, v} :=
  pqRegularity_admissible_reduction.{u, v}
    Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible.{u, v}

end Langlands.Aubert.General.RepresentedParabolic
