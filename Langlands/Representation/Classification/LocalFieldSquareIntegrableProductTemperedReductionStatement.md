# Reduction of Jacquet’s product theorem

`Langlands.Classification.LocalFieldSquareIntegrableProductTemperedReductionStatement`
is an internal implication between four Library statements. Its hypotheses are

* `Langlands.AllFieldBZ.SegmentHeadSquareIntegrableStatement`, including the realization of irreducible essentially square-integrable representations of positive rank as segment heads,
* `Langlands.AllFieldBZ.Classification.UnlinkedSegmentHeadProductIrreducibleStatement`, irreducibility for pairwise unlinked heads of positive total degree, and
* `Langlands.AllFieldBZ.Classification.TemperedProductPreservationStatement`, preservation of analytic temperedness for irreducible tempered factors of positive total rank.

The conclusion is `Langlands.Classification.LocalFieldSquareIntegrableProductTemperedStatement`, with the original normalized product, every Haar measure on the central quotient and no restriction on total rank. In particular the implication includes the empty product. The reduction isolates the use of unitarity of the central characters to rule out linkage, extending the argument of `SquareIntegrableSegmentNonlinkageProof` to the arbitrary local fields in the conclusion.
