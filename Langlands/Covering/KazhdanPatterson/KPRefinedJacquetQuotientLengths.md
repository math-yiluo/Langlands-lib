# Jacquet length bounds from induction embeddings

Module `Langlands.Covering.KazhdanPatterson.KPRefinedJacquetQuotientLengths`.

`kpJacquetLength` is the composition length of the normalized Jacquet
module on an actual block shape. For a refinement,
`kpJacquetLength_eq_repLength_refined` computes it by restricting first to
the coarse shape and then to the fine shape. The proof transports Jacquet
transitivity from the covered Levis indexed by root sets to the covered
Levis of the two shapes.

An embedding of an irreducible representation into normalized induction
of an irreducible Levi representation gives a quotient of the coarse
Jacquet module by Frobenius reciprocity. Fine Jacquet restriction on the
coarse Levi is exact by localization along the relative radical. Thus the
length of the refined quotient bounds the fine Jacquet length below.

For two such embeddings, suppose one element of the coarse Levi acts by
distinct scalars on the inducing representations. Subtracting either
scalar from the action separates the two projections of the coarse
Jacquet module, so the two quotient maps jointly surject onto the
product. Relative Jacquet restriction preserves this surjection and
adds the lengths of its two targets. This gives
`kpJacquetLength_ge_of_two_induction_embeddings`.

The proof uses the Frobenius reciprocity of Kaplan, Lapid and Zou,
Proposition 5.2(6), and Jacquet restriction in stages. The two
quotients are the numerical form of the use of (A.4) and (A.5) in
Lapid and Mínguez, Appendix A, Lemma A.9.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
