# Restricting an adjoint Weil–Deligne pair to matrix weights

`MatrixWeightPairsStatement` gives a matrix criterion for the opposite
weight representations used in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, proof of
Lemma A.6.1, Appendix A.6, pp. 154–155. This is a derived linear algebra
result. For a diagonal split centre, entry $(i,j)$ has weight
$\xi_i-\xi_j$, where the $\xi_i$ are the characters of the diagonal
entries. The statement allows any additive abelian group of labels.

Let $A$ be a finite complex Weil–Deligne pair for a topological space
with a group structure $G$ and a specified twisting character. Suppose
its group representation is continuous. Let $R$ embed its vector space
linearly into $n$ by $n$ complex matrices. The conditions in
`MatrixWeight.Adjoint` require the following.

* The image is closed under conjugate transpose.
* For each $g$, the action in matrices is either conjugation by $U$
  preserving the label blocks, or negative transpose followed by
  conjugation by $U$ sending each label block to the opposite block.
* The monodromy acts by $X\mapsto NX-XN$ for a block diagonal $N$.

For each $\beta$, `MatrixWeight.space` consists of the vectors whose
matrices vanish outside the entries with $\xi_i-\xi_j=\beta$. All these
subspaces are stable under both actions. The restricted pairs have
continuous group representations and the dual of the pair at $\beta$
is equivalent, including monodromy, to the pair at $-\beta$. The claim
includes zero and absent weights. It needs no choice of absolute root
basis and makes no claim that a given parameter has such a matrix model.
