# Well-definedness of the cuspidal support (Renard VI.7.1, Lemma): proof

`leviCuspidalSupportAssociation`, in namespace
`Langlands.Aubert.General.RepresentedParabolic`, proves the proposition
`LeviCuspidalSupportAssociationStatement.{u, v}` (module
`Exponents/LeviCuspidalSupportAssociationStatement`). It has no hypotheses, and the field
universe `u` and the representation-carrier universe `v` are independent.

The setting is a connected reductive group `G` over a nonarchimedean local field `F` of any
characteristic, with the canonical rational-point topology and the retained
local-compactness and nonarchimedean-group instances on `G(F)`. Let `P₁ = M₁N₁` and
`P₂ = M₂N₂` be actual rational parabolics with rational Levis, matching geometric unipotent
radicals and multiplication isomorphisms, and give each `Mᵢ(F)` the topology
`leviPointTopology lᵢ hlᵢ`. Let `π` be an irreducible smooth representation of `G(F)` and
`ρᵢ` an irreducible smooth representation of `Mᵢ(F)` that is supercuspidal in the
written-out sense (its Jacquet module vanishes along every proper actual rational parabolic
of `Mᵢ`) and a subquotient of `r_{Pᵢ}^G π`. Then there are `g ∈ G(F)` and a group-scheme
isomorphism `φ : M₁ ≅ M₂` with `φ ≫ l₂ ≫ p₂ = l₁ ≫ p₁ ≫ Int(g)`, and a linear equivalence
`ρ₁ ≃ ρ₂` intertwining `ρ₁` with `ρ₂ ∘ φ`.

The statement assumes no standardness, admissibility, unimodularity,
presentation-existence, quotient-compactness, Jacquet-admissibility, geometric-lemma or
Weyl-group hypothesis.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026 (`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`), VI.7.1, Lemma and
proof, printed p.180 / PDF p.186. Renard realizes each `ρᵢ` as a quotient of `r_{Pᵢ}^G π`
(Lemma VI.3.6, with VI.6.1 and VI.6.4), turns it by Frobenius reciprocity into an embedding
of `π` in `i_{Pᵢ}^G ρᵢ`, and concludes by the Theorem of VI.5.4.

## Implemented proof

The theorem applies the conditional assembly
`leviCuspidalSupportAssociation_reduction` (module
`Exponents/LeviCuspidalSupportAssociationReduction`) to four unconditional proofs:

| Premise | Proof | Module |
| --- | --- | --- |
| `RationalPointsFiniteLengthAdmissibleStatement` (VI.6.3, finite length ⇒ admissible) | `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible` | `Aubert/General/RationalFiniteLengthAdmissibleProof` |
| `ArbitraryParabolicJacquetAdmissibilityStatement` (VI.6.1, Corollary) | `arbitraryParabolicJacquetAdmissibility` | `Exponents/ArbitraryParabolicJacquetAdmissibilityProof` |
| `RepresentedSupercuspidalSubquotientRealizationStatement` (VI.3.6, Lemma) | `representedSupercuspidalSubquotientRealization` | `Exponents/RepresentedSupercuspidalSubquotientRealizationProof` |
| `LeviSupercuspidalInductionAssociationStatement` (VI.5.4, Theorem) | `leviSupercuspidalInductionAssociation` | `Exponents/LeviSupercuspidalInductionAssociationProof` |

Inside the imported assembly:

1. `π` is irreducible, hence of finite length, so the first premise makes it admissible and
   the second makes each Jacquet module admissible on the literal Levi image; transport
   along `leviPointsEquiv` gives admissibility of `r_{Pᵢ}^G π` on `Mᵢ(F)`.
2. The third premise realizes each supercuspidal subquotient `ρᵢ` as a quotient of
   `r_{Pᵢ}^G π`. The quotient map is nonzero, and the inverse of the actual Frobenius
   equivalence `leviFrobeniusReciprocity` turns it into a nonzero, hence injective,
   intertwiner `π → i_{Pᵢ}^G ρᵢ`.
3. The inductions have carrier universe `max u v`, `π` has carrier universe `v`. The lift
   `SmoothRep.universeLift.{u} π` is irreducible and embeds in both inductions, so it is a
   common irreducible subquotient of `i_{P₁}^G ρ₁` and `i_{P₂}^G ρ₂`.
4. The second conjunct of the fourth premise is a list of equivalent conditions; the
   implication from the common-subquotient condition to association gives the conclusion.

The source also cites VI.6.4 to describe the composition factors of the Jacquet modules;
the implemented proof starts from the subquotient witnesses of the statement and obtains
Jacquet admissibility directly from admissibility of `π`, so it does not use VI.6.4. This
module adds only the composition of the assembly with the four proofs. The theorem uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.
