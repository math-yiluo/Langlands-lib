# Products of tests on the determinant norm one group

Let $K$ be a number field and $r>0$. `kpTraceLinearQuotient` assembles a restricted tuple of local matrices into an adelic matrix and then removes the positive scalar specified by its determinant norm. The target $G$ is the determinant norm one subgroup. The model uses `kpNumberFieldAdelicLinearHomeomorph` with parameter one, so its levels coincide with the integral subgroups outside a finite set. For a character $\Omega$ on $Z(G)$, `kpTraceLinearRestriction` inserts a local central matrix at one place, applies this normalization and evaluates $\Omega$.

Suppose $\Omega$ is continuous and trivial on the rational centre. For a family of local factors satisfying `IsKPRestrictedTest` with these local restrictions, `exists_kpTraceLinearProduct` provides a `KPTraceCentralTest` for any given Haar measure on $Z(G)$. Its character is $\Omega$, its full average satisfies `KPTraceCoverData.IsLinearProduct`, and its compact test vanishes wherever that average vanishes.

## Proof

The positive scalar and the normalized matrix are product coordinates, so the normalization is an open quotient map. Centrality of the normalized tuple forces each coordinate of the original tuple to be central. Indeed, `kpTrace_normOne_center_scalar` identifies the normalized matrix with a scalar, and normalization changes each coordinate by a central factor. Conversely, an inserted central matrix commutes with every restricted tuple, so its image is central by surjectivity.

These facts verify the hypotheses of `IsKPTestQuotient.descend`. For the resulting test on $G$, the compact reduction of the centre from `kpTraceNormOneEmbedding_compact` gives `IsKPFullTest.realize`, here with the trivial finite group. Local compactness and second countability pass to $G$ from the full adelic group by the open quotient map. Finally, a matrix in $G$ is unchanged by normalization. Taking its tuple of local coordinates and enlarging the exceptional set to include the discrepancies between the two systems of levels gives the required product formula from `IsKPRestrictedTest.product`.
