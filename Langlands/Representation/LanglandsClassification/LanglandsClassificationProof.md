# The Langlands classification (Renard VII.4.2): proof

Module `Langlands.Representation.LanglandsClassification.LanglandsClassificationProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

The module proves one theorem,

`langlandsClassification : LanglandsClassificationStatement.{u, v}`.

It has no hypotheses. The field universe `u` and the representation-carrier universe `v` are
independent.

## Statement

`LanglandsClassificationStatement.{u, v}` (module `LanglandsClassificationStatement`) is the
conjunction of three propositions. Each one quantifies over a nonarchimedean local field
`k : Type u`, a connected reductive group `G` over `k` whose rational points are locally
compact and nonarchimedean, and a fixed `(T, i, ν, D)` that determines the minimal parabolic
and the coroots:

- (i) `LanglandsQuotientUniqueStatement`: for every Langlands triplet `(P = MN, σ, ψ)` with
  `σ` on a carrier in `Type v`, the normalized induced representation `i_P^G(σ ⊗ ψ)` has an
  irreducible quotient. All its surjections onto irreducible representations with carriers
  in `max u v` have the same kernel (`Classification.IsIrreducibleHead`).
- (ii) `LanglandsQuotientInjectiveStatement`: if an irreducible `π` is a quotient of both
  `i_{P₁}^G(σ₁ ⊗ ψ₁)` and `i_{P₂}^G(σ₂ ⊗ ψ₂)` for two Langlands triplets, then the
  simple-root indices are equal (`J₁ = J₂`). Moreover `‖ψ₁‖` and `‖ψ₂‖` agree on points of
  `M₁(F)` and `M₂(F)` with the same image in `G(F)`, and there is a linear equivalence
  `σ₁ ⊗ ψ₁ ≃ σ₂ ⊗ ψ₂` that intertwines the two actions along such pairs of points.
- (iii) `LanglandsQuotientExhaustiveStatement`: assume `i` is a maximal split torus, `ν` is
  generic and its dynamic parabolic is minimal. Then every irreducible smooth representation
  `π` of `G(F)` on a carrier in `Type v` is a quotient of `i_P^G(σ ⊗ ψ)` for some Langlands
  triplet `(P = MN, σ, ψ)` with `σ` on a carrier in `Type v`.

The statement's Markdown page, `LanglandsClassificationStatement.md`, gives the exact
correspondence with the source. It also explains how conditions (ii) compare the two Levi
subgroups through their images in `G(F)`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026 (`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`), VII.4.2, Theorem,
printed p.243 / PDF p.249, proof to printed p.246 / PDF p.252.

## Implemented proof

The theorem applies the conditional reduction

`langlandsClassificationFromInputs : LanglandsClassificationFromInputsStatement.{u, v}`

(module `LanglandsClassificationFromInputsProof`) to unconditional proofs of its four
premises. Each premise is used at the universes `u, v`:

| Premise | Source | Proof | Module |
| --- | --- | --- | --- |
| `LeviSecondAdjointnessStatement.{u, v}` | VI.9.6, Theorem (VI.9.6.1) | `leviSecondAdjointness` | `Langlands.Representation.Exponents.LeviSecondAdjointnessProof` |
| `LeviInductionFiniteLengthStatement.{u, v}` | VI.6.2 | `leviInductionFiniteLength` | `Langlands.Representation.Exponents.LeviInductionFiniteLengthProof` |
| `RationalPointsIrreducibleAdmissibleStatement.{u, v}` | VI.2.2 | `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` | `Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof` |
| `LeviJacquetFiniteLengthStatement.{u, v}` | VI.6.4 | `leviJacquetFiniteLength` | `Langlands.Representation.Exponents.LeviJacquetFiniteLengthProof` |

The four statements are respectively second adjointness for actual rational parabolics
`P = MN` and `P̄ = M N̄` (carriers in `max u v`), finite length of `i_P^G`, admissibility of
irreducible smooth representations of `G(F)`, and finite length of `r_P^G`.

The reduction follows Renard's proof, as `LanglandsClassificationFromInputsProof.md`
describes:

- part (i) combines second adjointness for `P` and its opposite parabolic, finite length of
  `i_P^G(σ ⊗ ψ)`, the VII.4.1 Lemma and the identity support of the opposite intertwining
  space;
- part (ii) derives mutual rigidity of two Langlands triplets with a common irreducible
  quotient from second adjointness and the VII.4.1 Lemma;
- part (iii) selects an opposite standard exponent of maximal positive part using admissibility
  and finite length of the irreducible `π`. Langlands' combinatorial lemma V.3.18 determines a
  larger standard Levi to which the exponent restricts. Finite length of the corresponding
  Jacquet module supplies an irreducible subrepresentation, whose untwist is tempered by the
  temperedness criterion. Second adjointness then turns the embedding of `σ ⊗ ψ` into the
  Jacquet module of `π` into a surjection `i_P^G(σ ⊗ ψ) → π`.

The present module adds no mathematics beyond this application.

## Axioms

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
