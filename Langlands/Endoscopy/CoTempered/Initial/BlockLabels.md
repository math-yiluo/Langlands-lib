# Weil classes read from a swapped character

`TemperedBlockLabels.ofTrace` applies `InitialOrdinary.matchLabel` with the identity embedding on the space of irreducible Weil classes. The Weil coordinate map is surjective and the table length is positive. This recovers both the actual class and the length without requiring that the second class was already given a table name.

For `ofBlock`, the tensor formula at Deligne argument one computes the trace of the co-tempered block. Triviality of the Deligne action on its first factor identifies the Weil restriction along the norm graph. The singleton constituent formula gives its base. `ofGL` takes the trace twice, first on the Arthur tensor and then on the Deligne tensor, whose second factor has dimension one.

For `JacquetTarget.labelsOfTrace` the assumed equality at matched indices and the good-block realization give the required tensor character. For `StarPacketCase.ambientLabelsOfTrace` the presentation partitions the indices into kept and inserted occurrences. On a kept block the trace catalog compares the two groups at equal ground Weil coordinates. On either inserted occurrence the GL index is the unique index, so the GL trace calculation applies. These are the label comparisons of `JacquetTraceRowsStatement`.
