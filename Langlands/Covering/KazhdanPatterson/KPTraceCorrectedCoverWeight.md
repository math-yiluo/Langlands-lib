# Discrete trace weights with corrected outside levels

`CorrectedCoverWeight` gives a formula for each summand on the corrected trace index with the prescribed central action. Its weight for a tensor operator is a common scalar times the product of the selected genuine local traces and the archimedean block value. The genuine local models have the specified isotypic and central properties and are fixed as the tests vary. The outside tests are the units specified by `CorrectedPlaces`.

`correctedCoverWeight` proves existence of a nonzero scalar with this property for realized tensors, nonzero covering multiplier, compatible cutoffs and positive selected scales under the stated measure hypotheses. It takes a normalized block containing all exceptional places, including those where the covering level changed. The finite factorization from `realizedCoverBlock` gives the local models and a nonzero finite multiplier. Outside the block the corrected units and fixed line give the required projection. Applying `exists_blockScale` with the split central character then yields the formula, with scalar the product of the block and finite multipliers.

This is the specialization of the corrected block calculation to the local terms of `KPTracePlace`. It makes no assertion identifying the scalar with the ordinary one.
