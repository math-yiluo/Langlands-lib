# The cuspidal support map is surjective with finite fibres (Renard VI.7.1): proof

`leviCuspidalSupportSurjective`, in namespace
`Langlands.Aubert.General.RepresentedParabolic`, proves the proposition
`LeviCuspidalSupportSurjectiveStatement.{u, v}` (module
`Exponents/LeviCuspidalSupportSurjectiveStatement`). It has no hypotheses, and the field
universe `u` and the representation-carrier universe `v` are independent.

The setting is a connected reductive group `G` over a nonarchimedean local field `F` of any
characteristic, with the canonical rational-point topology and the retained
local-compactness and nonarchimedean-group instances on `G(F)`. Fix an actual rational
parabolic `P = MN` with rational Levi, matching geometric unipotent radical and
multiplication isomorphism, give `M(F)` the topology `leviPointTopology l hl`, and let `ρ`
be an irreducible smooth representation of `M(F)` that is supercuspidal in the written-out
sense (its Jacquet module vanishes along every proper actual rational parabolic of `M`).
Then:

- some irreducible smooth `π` of `G(F)`, with carrier universe `max u v`, has a surjective
  intertwiner `r_P^G π → ρ`;
- there are `n` and irreducible representations `π₀ 0, …, π₀ (n-1)` of `G(F)`, with carrier
  universe `v`, such that every irreducible `π` with carrier universe `v` having `ρ` as a
  subquotient of `r_P^G π` is isomorphic to some `π₀ i`.

The statement assumes no standardness, admissibility, unimodularity,
presentation-existence, quotient-compactness, Jacquet-admissibility, geometric-lemma or
Weyl-group hypothesis.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026 (`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`), VI.7.1, Proposition
and proof, printed p.180 / PDF p.186. Renard takes an irreducible subrepresentation of the
finite-length `i_P^G ρ` (VI.6.2) and applies Frobenius reciprocity; for the finiteness he
realizes `ρ` as a quotient of `r_P^G π` (Lemma VI.3.6, with VI.6.1), so that `π` embeds in
`i_P^G ρ`, which has finitely many irreducible subquotients.

## Implemented proof

The theorem applies the conditional assembly
`leviCuspidalSupportSurjective_reduction` (module
`Exponents/LeviCuspidalSupportSurjectiveReduction`) to four unconditional inputs:

| Premise | Proof | Module |
| --- | --- | --- |
| `LeviInductionFiniteLengthStatement` (VI.6.2) | `leviInductionFiniteLength_reduction leviCuspidalEmbedding leviSupercuspidalInductionAssociation` | `Exponents/LeviInductionFiniteLengthReduction`, `Exponents/LeviCuspidalEmbeddingProof`, `Exponents/LeviSupercuspidalInductionAssociationProof` |
| `RationalPointsFiniteLengthAdmissibleStatement` (VI.6.3, finite length ⇒ admissible) | `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible` | `Aubert/General/RationalFiniteLengthAdmissibleProof` |
| `ArbitraryParabolicJacquetAdmissibilityStatement` (VI.6.1, Corollary) | `arbitraryParabolicJacquetAdmissibility` | `Exponents/ArbitraryParabolicJacquetAdmissibilityProof` |
| `RepresentedSupercuspidalSubquotientRealizationStatement` (VI.3.6, Lemma) | `representedSupercuspidalSubquotientRealization` | `Exponents/RepresentedSupercuspidalSubquotientRealizationProof` |

The VI.6.2 input is the assembly `leviInductionFiniteLength_reduction` applied to
the proofs of Corollary VI.2.1 and of the Theorem of VI.5.4; it is written out
here so that this module does not depend on a separate proof module of VI.6.2.

Inside the imported assembly, let `I = i_P^G ρ`:

1. **Surjectivity.** `ρ` is irreducible, hence of finite length, so `I` has finite length
   by the VI.6.2 input. `I` is nonzero (`nontrivial_normalizedInduction`), so it has an
   irreducible subrepresentation `π`
   (`SmoothRep.RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength`).
   The actual Frobenius equivalence `leviFrobeniusReciprocity` carries the nonzero
   inclusion to a nonzero intertwiner `r_P^G π → ρ`, which is surjective because `ρ` is
   irreducible.
2. **Finite fibres.** `SmoothRep.finiteLengthIrreducibleSources`, applied to `I` with source
   carrier universe `v`, gives finitely many irreducible `π₀ i` such that every irreducible
   `π` with a nonzero intertwiner `π → I` is isomorphic to one of them. For an irreducible
   `π` having `ρ` as a subquotient of `r_P^G π`, the second and third inputs make `π` and
   then `r_P^G π` admissible (transported to `M(F)` along `leviPointsEquiv`); the fourth
   realizes `ρ` as a quotient of `r_P^G π`, and inverse Frobenius gives the required
   nonzero intertwiner `π → I`.

This module adds only the composition of the assemblies with the proofs. The
theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
