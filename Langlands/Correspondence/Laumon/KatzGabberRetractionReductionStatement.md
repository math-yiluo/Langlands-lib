# The retraction theorem from Katz's special-cover equivalence

The module `Langlands.Correspondence.Laumon.KatzGabberRetractionReductionStatement` defines one
proposition:

- `KatzGabberRetractionReductionStatement`: `SpecialCoverEquivalenceStatement` (of
  `Langlands.Correspondence.Laumon.SpecialCovers`) implies `KatzGabberRetractionStatement` (of
  `Langlands.Correspondence.Laumon.CanonicalExtension`), both in the same universe `u`.

The file states the implication and does not prove it.

## Source

Katz (1986), *Local-to-global extensions of representations of fundamental groups*, proves the
retraction theorem as a chain of corollaries of his Main Theorem (1.4.1), p. 76, which says that
inverse image from special coverings of `𝔾_m` to finite étale coverings of the punctured
neighbourhood of the end is an equivalence of categories:

- Corollary (1.4.7), p. 81: the induced map from the Galois group of the local field to the
  quotient `π₁(𝔾_m)(special)` classifying special coverings is an isomorphism;
- (1.4.8) and Corollary (1.4.9), p. 82: the same over the separable closure of the constants,
  compatibly with the exact sequences with quotient `Gal(K^sep/K)`;
- Corollary (1.4.10) (Retraction Theorem), pp. 82–83: the composite of the projection onto the
  special quotient with the inverse of this isomorphism is the unique continuous retraction of
  the local monodromy map that is trivial on the kernel of the quotient classifying coverings
  tame at the other end and maps the geometric fundamental group into inertia; its restriction to
  the geometric fundamental group is the unique such retraction there;
- Corollary (1.4.11), p. 83: local monodromy is injective.

Laumon (1987), Théorème (2.2.2.2), p. 157, quotes the result for the henselian trait at `0` with
coverings tame at `∞`.

`SpecialCoverEquivalenceStatement` is the Library's form of the Main Theorem (1.4.1) for the
punctured henselian end trait at an end `e` (special coverings are tame at `e.opposite`), and
`KatzGabberRetractionStatement` is its form of (1.4.10)–(1.4.11) at `e`: injectivity of local
monodromy modulo the tame kernel at the opposite end, existence and uniqueness of the Katz–Gabber
retraction, its kernel equal to the kernel of the special quotient, and the geometric uniqueness
clause. The proposition `KatzGabberRetractionReductionStatement` records that Katz derives the
second from the first.
