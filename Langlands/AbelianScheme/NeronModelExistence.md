# Existence of Néron models of abelian varieties over a DVR

Module `Langlands.AbelianScheme.NeronModelExistence`. The theorem
`Langlands.AbelianScheme.neronModelExistence` proves the Library statement
`Langlands.AbelianScheme.NeronModelExistenceStatement`: for every discrete
valuation ring `V` with fraction field `K` and every abelian variety `B` over
`K`, there is a commutative Néron model of `B` over `V`
(`Langlands.AbelianScheme.NeronModel V K B`), with its generic fibre identified
with `B` as a commutative group scheme.

## Proof

The theorem is a composition of five Library results:

- `Langlands.AlgebraicGeometry.dvrSmootheningStatement` (module
  `Langlands.AlgebraicGeometry.DvrSmootheningProof`) proves
  `DvrSmootheningStatement`: every scheme `X` of finite type over a discrete
  valuation ring `R` with smooth generic fibre has a proper morphism
  `g : X' ⟶ X` to it, an isomorphism on generic fibres, such that every
  `R'`-valued point of `X` over `R` lifts through `g` to a point of an open
  subscheme of `X'` smooth over `R`. Here `R'` is any discrete valuation
  ring with a local homomorphism `R → R'` of ramification index one in the
  sense of BLR §3.6, Definition 1: the image of a uniformizer of `R` is a
  uniformizer of `R'`, and the residue field extension is separable.
- `Langlands.AbelianScheme.weakNeronModelExistenceReduction` turns it into a
  proof of `WeakNeronModelExistenceStatement`: an abelian variety over `K` has
  a smooth, separated, quasi-compact model over `V`, locally of finite type,
  with the weak Néron mapping property.
- `Langlands.AlgebraicGeometry.birationalGroupLawSolution` (module
  `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionProof`) proves
  `BirationalGroupLawSolutionStatement`: every `R`-birational group law on
  a smooth, separated, surjective (hence faithfully flat) scheme `X` of
  finite type over a discrete valuation ring `R` has a solution. If the law is defined on the
  whole generic fibre of `X ×_R X` and both universal translations map onto
  that generic fibre, the solution can be chosen with domain all of `X`.
- `Langlands.AbelianScheme.neronModelOfWeakNeronModel` (module
  `Langlands.AbelianScheme.NeronModelOfWeakNeronModelProof`) proves
  `NeronModelOfWeakNeronModelStatement`: a weak Néron model yields a smooth,
  separated, surjective model of finite type, with an isomorphism of its
  generic fibre with the abelian variety and an `R`-birational group law
  defined on the whole generic fibre of the relative square, with both
  universal translations onto it there. Each solution of this law whose
  domain is the whole model is a Néron model.
- `Langlands.AbelianScheme.neronModelExistenceReduction` combines the three
  statements above into `NeronModelExistenceStatement`.

The first reduction starts with the projective schematic closure of the
abelian variety and takes the smooth locus of its smoothening. Properness and
the lifting property for extensions of ramification index one give the weak
Néron mapping property. The reduction carries the isomorphism from the
abelian variety to the actual generic fibre of the smooth locus.

The second reduction uses `NeronModelOfWeakNeronModelStatement` to obtain a
model with a birational group law. The model is smooth, separated,
surjective, quasi-compact and locally of finite type, so
`BirationalGroupLawSolutionStatement` applies to it. The law is defined on
the whole generic fibre of the relative square and both universal
translations map onto it there; this is the hypothesis of the full-domain
clause, which therefore embeds the entire model as an open subscheme of a
solution group scheme. The last clause of
`NeronModelOfWeakNeronModelStatement` gives the Néron mapping property on
that group scheme. The induced generic-fibre embedding
has dense image and is proper because its source is proper and its target
is separated. A proper open immersion with dense image is an isomorphism,
so composing it with the model's generic-fibre isomorphism identifies the
generic fibre of the solution with the original abelian variety.
`NeronModel.ofScheme` then uses the Néron mapping property to lift the
commutative group structure and retain that identification as an
isomorphism of commutative group schemes.

## Provenance

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §1.3,
Corollary 2 and the construction on printed pp. 16–18. The construction
uses the smoothening process of §3.1, Theorem 3 (printed pp. 60–61), the
lifting property of §3.6, Lemma 5 (printed p. 79), the weak Néron property
of §3.5, Proposition 3 (printed pp. 74–75), the construction of §4.3,
Propositions 4 and 5 (printed pp. 106–107), the birational group-law
existence theorem of §5.1, Theorem 5 (printed pp. 113–114) and the Néron
mapping property of §4.4, Corollary 4 (printed pp. 110–111). The passage
from the underlying Néron model to the commutative group scheme uses §1.2,
Proposition 6 (printed p. 14).
Literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`.
SHA-256 `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
