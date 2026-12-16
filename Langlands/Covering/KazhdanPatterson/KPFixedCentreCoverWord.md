# Covered word traces with support-controlled representatives

Fix a full central character trivial on the automorphic subgroup and equal to the chosen faithful character on the coefficient group. Use a nonzero finite invariant measure on the automorphic quotient. The reference test has this character on passage to the split quotient, and its central measure is Haar.

`KPTraceCoverData.HasCoverTestTrace` requires the same value for a rational quotient trace of an anti-genuine representative supported inside its full average and a sector trace of its factors on the automorphic space.

`KPTraceCoverData.exists_sectorTest` starts with a restricted family of full factors and a `HasKPProductOperatorTrace` realization. It gives a compact anti-genuine representative with support contained in the support of its full average. Its cut has a trace on the rational quotient equal to a `HasKPSectorTrace` for the same factors on the specified automorphic space.

The representative comes from `exists_kpTraceCoverProduct`. Surjectivity of the map from the restricted product to the split quotient gives equality of the two full averages by `HasKPTestProduct.unique`. The equality of their characters on the quotient centre follows by lifting each central element using `kpTraceSplit_center_iff`. The two central measures agree by construction. This permits `kpTraceOperatorTrace.of_full_eq` to transfer the trace between the cuts. Finally `exists_kpSplitCentreQuotient_intertwiner` and `kpTraceOperatorTrace.realizesCut` transport it to the automorphic space.

`KPTraceCoverData.exists_coverWordTest` applies this result to every outside Hecke word. The reference cut is assumed to be realized by a trace-class operator on the automorphic space. Its trace gives the initial product realization. Each place occurring in the word contributes one convolution with its ordered subword, by `IsTameWordOperator.convolution`. The conclusions of `HasKPProductOperatorTrace.replaceFactors` and `restricted_coverWordInsert` supply the trace-class and restricted test hypotheses after these insertions.
