# Normalized parabolic induction preserves finite length (Renard VI.6.2): proof

`leviInductionFiniteLength`, in namespace `Langlands.Aubert.General.RepresentedParabolic`,
proves the proposition `LeviInductionFiniteLengthStatement.{u, v}` (module
`Exponents/LeviInductionFiniteLengthStatement`). It has no hypotheses, and the field
universe `u` and the representation-carrier universe `v` are independent.

The setting is a connected reductive group `G` over a nonarchimedean local field `F` of any
characteristic. `G(F)` carries the canonical rational-point topology and the retained
local-compactness and nonarchimedean-group instances. Let `p : P ⟶ G` be an actual rational
parabolic with rational Levi `l : M ⟶ P`, matching geometric unipotent radical `r` and
multiplication isomorphism `hmul`, and give `M(F)` the topology `leviPointTopology l hl`.
Then the normalized induction `leviInductionFunctor p l r hp hr hl hmul` sends every smooth
representation of `M(F)` of finite length (`SmoothRep.HasFiniteLength`, finite length of
the group-algebra module) to one of finite length.

The statement assumes no standardness, admissibility, unimodularity,
presentation-existence, quotient-compactness, Jacquet-admissibility, geometric-lemma or
Weyl-group hypothesis.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026 (`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`), VI.6.2, Lemma and
proof, printed p.178 / PDF p.184. Renard treats a supercuspidal `τ` by the Theorem of VI.5.4
and a general irreducible `τ` by embedding it in some `i_{P'}^M ρ` with `ρ` supercuspidal
(Corollary VI.2.1), then using exactness and transitivity of induction.

## Implemented proof

The theorem applies the conditional assembly
`leviInductionFiniteLength_reduction` (module `Exponents/LeviInductionFiniteLengthReduction`)
to two unconditional proofs:

| Premise | Proof | Module |
| --- | --- | --- |
| `LeviCuspidalEmbeddingStatement` (VI.2.1, Corollary) | `leviCuspidalEmbedding` | `Exponents/LeviCuspidalEmbeddingProof` |
| `LeviSupercuspidalInductionAssociationStatement` (VI.5.4, Theorem) | `leviSupercuspidalInductionAssociation` | `Exponents/LeviSupercuspidalInductionAssociationProof` |

Inside the imported assembly the argument follows Renard's route:

1. `leviInduction_preservesFiniteLength_of_irreducibles` reduces the claim to irreducible
   `σ`, by induction on the length, using the exactness of normalized induction
   (`leviParabolicFunctorsExact`).
2. The VI.2.1 embedding, applied to the connected reductive group `M`, gives an actual
   rational parabolic `Q = N V` of `M`, an irreducible supercuspidal `ρ` of `N(F)` and an
   injective intertwiner `σ → i_Q^M ρ`.
3. `LeviParabolicExtensionDatum.ofExtension` builds an actual rational parabolic `R` of `G`
   with Levi `N`, and `LeviParabolicExtensionDatum.leviInduction_iso` (transitivity,
   `leviParabolicTransitivity`) identifies `i_R^G` with `i_Q^M ⋙ i_P^G`.
4. The first conjunct of VI.5.4, applied with both parabolics equal to `R` and both
   representations equal to `ρ`, gives a composition series of `i_R^G ρ`, hence finite
   length.
5. Finite length passes to `i_P^G (i_Q^M ρ)` through the isomorphism of step 3, and then to
   its subrepresentation `i_P^G σ` through `leviInduction_hasFiniteLength_of_injective`.

This module adds only the composition of the assembly with the two proofs. The theorem uses
only the axioms `propext`, `Classical.choice` and `Quot.sound`.
