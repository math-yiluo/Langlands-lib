# The function field in a point completion

`PointCompletionChoice.baseEmbedding` is the composite of the inclusion of the function field in the decomposition field with the chosen Laurent series embedding. The valuation comparison with the separable closure follows from the extension property of the closure valuation. On the chart, the centre is the point prime by the datum's integrality clause. A denominator outside that prime has value one, so the same comparison on the stalk gives its maximal ideal as centre.

`denseRange_baseEmbedding` assumes that the chosen affine chart has a Dedekind ring of sections, the prime of the point in that ring is nonzero, the point has finite residue field, and the function field has positive characteristic. It constructs a dense Laurent series embedding from the chart's place. Extending that embedding to the separable closure at the prescribed prime supplies a second datum. The two decomposition-field embeddings define the same valuation relation, so uniqueness of completion identifies their Laurent series fields and their function-field embeddings. The second embedding is dense by construction.

This is the completion at a place of the function field in Serre, *Local Fields* (1979), Chapter II, §2 and §3, Theorem 1 and Corollary 1, printed pp. 27–31.
