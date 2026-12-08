# Uniform Jacquet lengths of products of segment socles

Module `Langlands.Covering.KazhdanPatterson.KPSegmentProductUniformJacquet`.

`KPMetaplecticTensorJacquetLengthFor` specializes the length consequence
of the metaplectic tensor Jacquet formula to a fixed covered family and
coefficient character.
`KPMetaplecticTensorJacquetLengthStatement.for_family` obtains it from
the statement for the parameter-\(c\) Kazhdan–Patterson family.

Fix a locally split covered family and a faithful coefficient character.
`KPMultisegmentOrdering.repLength_uniformJacquet_of_isSocleProduct`
applies at positive total rank to an ordered socle product whose segments
have a common positive cuspidal rank. It assumes
`KPMetaplecticTensorJacquetLengthFor` for that family. The pairing satisfies
the skew identity and has radical the \(n\)th powers, and the diagonal
cocycle is given by `torusPairing`. The block comparisons at positive rank
have cochains identically one. The Jacquet shape refines every segment block
into blocks of the common cuspidal rank. The length equals the number
of minimal representatives that send whole target blocks back into the
source blocks.

The proof uses the full segment Jacquet tensors to obtain the relative
cuspidal embedding. Each factor Jacquet module has length one, so the
assumed length formula for metaplectic tensors gives length one for
the relative Jacquet module on the inducing Levi. The geometric
filtration count therefore applies.
Under the same assumptions, with two coarse blocks of sizes \(aq\) and
\(bq\) and common cuspidal rank \(q\), the theorem
`KPMultisegmentOrdering.repLength_uniformJacquet_of_two_socles`
specializes the count to \(\binom{a+b}{a}\).

The tensor length premise is the length consequence of Kaplan, Lapid and Zou,
Proposition 5.1, p. 1068. The proof uses the segment Jacquet formula in
Proposition 7.2, p. 1082, and the geometric lemma in Proposition 5.7, p. 1071.
Lapid and Mínguez use the geometric lemma at type \((q,(\ell-1)q)\) in the
proof of Appendix A, Lemma A.9, where \(\ell\) is the combined segment length.
Here the geometric lemma is applied at the full uniform refinement to obtain
a numerical count from the surviving terms.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
