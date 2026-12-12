# A real obstruction to unitary conjugacy of regular norms

`HasRealNormObstruction D C a τ` says that in the real chart at the embedding τ the image of the unit a is conjugate to no member of the corresponding unitary group. The theorem `exists_realNormObstruction_of_no_unitary_conj` finds such an embedding for a regular twisted norm with no rational unitary conjugate, assuming quasi-splitness at every nonsplit finite place.

## Origin and proof

This is the contrapositive of the embedding argument in `HarrisClozelRegularNormEmbeddings` after local specialization. At split places `HarrisClozelSplitNormConjugacy` supplies the embedding. At other finite places `HarrisClozelNonsplitNormEmbedding` uses the quasi-split chart. If every real chart admits a unitary conjugate, pull each conjugator back by `realChartUnits`, then transport the unitary conjugate to the completion using change of coefficients. This gives the remaining embeddings by `hasRegularNormUnitaryEmbeddingAt_of_unitaryConj`. The local-to-global theorem `exists_unitary_conj_of_localRegularNormUnitaryEmbeddings` then produces a rational unitary conjugate.
