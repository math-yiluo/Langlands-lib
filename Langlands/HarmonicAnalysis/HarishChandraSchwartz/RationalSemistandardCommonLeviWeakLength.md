# A Weyl bound for weak Jacquet length along a common Levi

Let two semistandard parabolics have the same literal Levi containing the
centralizer of the fixed maximal split torus. Choose represented parabolic
data for them and an irreducible representation of the source Levi square
integrable modulo its centre for Borel Haar measure.
`repLength_leviUnitaryJacquetModule_le_card_commonLevi` bounds the length
of the unitary part of the normalized Jacquet module of its normalized
induction along the target parabolic by the cardinality of the Weyl
conjugacy quotient of the two Levis.

The tempered geometric-lemma bound sums over the double cosets whose
source intersection parabolic is the entire source Levi. The two
represented Levi models are canonically isomorphic because they represent
the same subgroup functor. The equivalence in `IsomorphicLeviPiece` gives
length one for every full term.

For each full term at `P z Q`, conjugation by `z` transports the target
Levi isomorphically to the source Levi. The maximal split tori in the
two Levis can be aligned by elements of those Levis, giving a
normalizer representative of the same double coset. The inverse of
this representative carries the source Levi onto the target Levi.
Equality in the Weyl conjugacy quotient means that the ratio of two
such inverse representatives lies in the Weyl subgroup of the
target Levi. Its lift then lies in the literal target Levi, because
the centralizer of the fixed torus lies in that Levi. The original
normalizer representatives thus belong to the same double coset.
`commonLeviFullPiecesEmbedding` is this injection. Finiteness of the
relative Weyl quotient gives the cardinality bound.

The argument combines Lemmas III.3.2 and III.3.3 and the length calculation
in the proof of Proposition V.1.1 of Waldspurger.
[La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
