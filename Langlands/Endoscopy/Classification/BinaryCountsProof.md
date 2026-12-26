# Counting occurrences from the identity trace

`Langlands.Endoscopy.Classification.binaryCounts` proves [`BinaryCountsStatement`](BinaryCounts.md).

By [BinaryRayProof](BinaryRayProof.md), the connected trace equality holds at all translates for cofinally small open levels. Evaluate at the identity. The split parameter has trace $1+1$ there by [BinaryParameterProof](BinaryParameterProof.md). On the packet side the trace in each occurrence is the dimension of its fixed space. Thus the sum of these dimensions is two.

Each occurrence contains a nonzero vector, by irreducibility. Smoothness and the finiteness of the packet give an open subgroup fixing one such vector in every occurrence. Taking a comparison level inside it shows that the packet is nonempty and has at most two occurrences. With two occurrences each of these fixed spaces has dimension one. Given any nonzero vector and any second vector in one occurrence, shrink the level to fix both as well. They lie in the same line, so the whole representation is one-dimensional.

If the two labels coincide, the determinant permutation must preserve their common class. An equivalence with its determinant twist would commute with the reflection on a line and also anticommute with it, since the determinant is $-1$ there. Invertibility rules this out. A single occurrence already has injective labeling.
