# Principal-series inputs for rank-two local correspondence

`KPRankTwoPrincipalSeriesStatement` isolates two assertions at fixed
compatible central characters ω and χ for the untwisted cover of GL₂(F).
The field, cover and genuine character are as in
`KPRankTwoLocalCorrespondenceStatement`. In particular F has characteristic
zero and contains all n-th roots of unity. The character χ restricts to ε
on the kernel and to ω along the scalar power map.

1. Every genuine irreducible admissible representation with central character
   χ and a nonzero proper standard Jacquet module has a character lift to a
   nonsupercuspidal representation with scalar character ω. The lift can be
   chosen essentially square-integrable if the original representation is
   essentially square-integrable modulo the centre for every Borel Haar measure.
2. Suppose a nonsupercuspidal representation with scalar character ω occurs as
   a character lift from a genuine representation with central character χ.
   Then it occurs from one with a nonzero proper standard Jacquet module and
   the same central character, or ω is the square of a character of Fˣ which
   is nontrivial on μₙ.

These are internal sufficient conditions suggested by separating the
principal-series case from the essentially square-integrable correspondence.
The square in the second assertion is the scalar character of a determinant
character in rank two. The assertions are hypotheses in the reduction below.

## Conditional reduction

`rankTwoLocalCorrespondence_of_principalSeries` takes these two assertions,
`KPQuasicuspidalSquareIntegrabilityStatement` in universe zero,
`KPMetaplecticCorrespondenceStatement` and `KPStarCharacterDeterminationStatement`.
It deduces the four assertions of `KPRankTwoLocalCorrespondenceStatement`.

* A genuine irreducible has a central character χ, which induces ω by restriction.
  Quasicuspidality gives essential square-integrability by hypothesis, so the
  general correspondence supplies a lift. In the other case use assertion 1.
* Injectivity follows from `rankTwo_injective_of_star`.
* Given an ordinary supercuspidal representation with ω trivial on μₙ, extend ω
  to a compatible genuine central character. The p-adic realization of F gives
  essential square-integrability of the ordinary representation. The general
  correspondence gives an essentially square-integrable preimage. If it had a
  nonzero proper Jacquet module, assertion 1 would give a nonsupercuspidal
  essentially square-integrable lift. Uniqueness up to equivalence in the
  general correspondence would make that lift supercuspidal, a contradiction.
* For odd n, if a quasicuspidal representation lifted to a nonsupercuspidal
  one, assertion 2 would apply. Injectivity and invariance of vanishing of
  coinvariants under equivalence exclude the first alternative. In the second,
  ω is trivial on μₙ by restriction. Every value of its square root there has
  both square and n-th power one, hence is one by `rankTwo_trivial_of_square`.
