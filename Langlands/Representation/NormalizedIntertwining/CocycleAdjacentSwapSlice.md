# Compatibility of the adjacent slices under exchange

The two ambient blocks occupy one interval of the merged shape, preserved
by their exchange. `adjacentPairEmbedding_swap` identifies the embeddings
of the pair group using equality of the merged shapes and transport of
the sum of the two ranks. The merged slot has the same index on both sides.

The outside functional is precomposed with the inverse tensor reindexing
on the other slots. On pure tensors this preserves the scalar coming from
the functional, and `adjacentPairSwapValueEquiv_tprod` identifies the two
merged values. It follows that slicing the exchanged compact section and
transporting the pair rank and coefficients gives `adjacentPairCompactOutputMap`.
