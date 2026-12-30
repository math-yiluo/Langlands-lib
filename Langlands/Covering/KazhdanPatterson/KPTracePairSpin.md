# Spin inclusion on the last two coordinates

`realPairRestriction` specializes restriction of spin covers to $w\mapsto\operatorname{diag}(I_k,w)$ for $k>0$. The construction adds $k$ leading coordinates one at a time. At each step the Clifford inclusion is continuous, preserves scalar spin elements and restricts spin coefficients. Its projection adds one leading identity entry to the matrix.

`realPair_index_zero` and `realPair_index_one` identify the two index embeddings with the initial and final segments of the ambient index set. Entrywise comparison on the two diagonal blocks and on the off-diagonal rectangles identifies iterated extension with the standard Levi embedding. The determinant is unchanged, and the construction takes orthogonal matrices to orthogonal matrices.
