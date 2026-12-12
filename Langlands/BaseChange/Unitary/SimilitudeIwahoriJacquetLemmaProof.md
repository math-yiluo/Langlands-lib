# Proof of Jacquet's lemma for the standard Iwahori subgroup of a similitude model

The module `Langlands.BaseChange.Unitary.SimilitudeIwahoriJacquetLemmaProof` proves
`SimilitudeIwahoriJacquetLemmaStatement` as the theorem `similitudeIwahoriJacquetLemma`.

## Proof

The proof introduces the binders of the statement and applies
`SimilitudeModel.PositiveElementaryParameter.fixedVectors_iwahori_ne_bot` of
`SimilitudeIwahoriContraction`, which has the same hypotheses and conclusion. That theorem
translates a nonzero `K`-fixed vector of the Jacquet module by the inverse of the
conjugating Levi element to a nonzero `C.leviIwahori p.shape`-fixed vector. It then checks
that `p.t` is an Iwahori contraction for `C.iwahori` and the radical of `p.shape`
(`PositiveElementaryParameter.isIwahoriContraction`, using the Iwahori factorization of
`SimilitudeIwahoriFactorization`). Finally it lifts the vector to a nonzero
`C.iwahori`-fixed vector by `Jacquet.fixedJacquetMap_surjective_of_iwahoriContraction` of
`IwahoriContractionAdmissibility`.
