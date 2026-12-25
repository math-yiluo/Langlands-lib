# Transport of the local normalization

`Langlands.Stabilization.Ordinary.Local.fullPlaceConjugacy` proves
`FullPlaceConjugacyStatement`, used for comparing the normalizations at
distinguished places in the arithmetic of Arthur, *A stable trace formula
III*, §8, pp. 121–123. The proof separates two effects of the square of
local fields in `FullPlace.Matches`.

First, the private lemma `fundamental_iff_conjugate` identifies the
residue primes and uses the compatibility on the rational $p$-adic
subfield (`FullPlace.OverPadic`) to regard the base isomorphism as an
algebra isomorphism over $\mathbb Q_p$. By
`InvariantFamily.relativeConjugacy_of_inflationCompatibility`, the
inflation and restriction axioms contained in `RelativeClassFormation`
give equality of the relative invariants before and after transport by
`relativeConjugacy`. Conjugation identifies the two Galois groups. Their
cardinalities are the two extension degrees, so the reciprocal degrees in
$\mathbb Q/\mathbb Z$ agree as well. This proves both directions of the
equivalence of fundamental class conditions.

Second, the private lemma `conjugate_map` composes a restriction and
coefficient map with the cohomology isomorphism. Functoriality of group
cohomology composes the coefficient maps in the forward direction and
uses the inverse group isomorphism for restriction. The two compatibility
equations of `FullPlace.Matches` identify these maps with those at the
second place: restriction along the first decomposition map, followed by
`relativeConjugacy`, is restriction along the second. Applying this
equality of maps to the given class and using the first calculation
proves the assertion.
