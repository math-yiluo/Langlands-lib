# Computing the classical block diagonals

`classicalBlockDiagonals` proves `ClassicalBlockDiagonalsStatement` for the p-adic determinant calculation in AGIKMS v3, Appendix A.6, Lemma A.6.1. The archimedean application is separate.

The proof gives the coordinates integer heights. Suppose the value of the transformed vector at any label $i$ is $d_i$ times the original coordinate there whenever all strictly higher coordinates vanish. Sort the labels by increasing height. Applying the criterion to a coordinate vector at position $j$ and reading position $i\geq j$ gives the entry $d_i\delta_{ij}$, including the case of equal heights. `ArtinBlocks.sorted` implements this argument and constructs the conjugating matrix.

An upper triangular invertible matrix has upper triangular inverse. Its diagonal product with that inverse gives reciprocal diagonal entries. This yields the opposite block by inverse transpose and the height $-i$, incorporating a conjugation from equality of parameter classes.

For a mixed block, use the coordinates $P\mapsto C P D^{-1}$ followed by `flatten`. The action in these coordinates is $P\mapsto U P V^{-1}$. With height $i-j$ the entry at $(i,j)$ only receives contributions from $(a,b)$ with $a\geq i$ and $b\leq j$. Among these, every pair other than $(i,j)$ has strictly greater height. The remaining coefficient is $U_{ii} V_{jj}^{-1}$.

For the signed square use $Z\mapsto C Z C^t$ followed by `squareCoords`. The coordinates on the subspace $Z^t=\delta Z$ are the independent upper entries. They determine $Z$ by the transpose relation. To prescribe those entries, form an upper triangular matrix $P$ using half the requested diagonal and set $Z=P+\delta P^t$. The action $Z\mapsto U Z U^t$ has the same entry calculation with height $i+j$, invariant under transposition. It gives coefficient $U_{ii} U_{jj}$ on each independent entry.
