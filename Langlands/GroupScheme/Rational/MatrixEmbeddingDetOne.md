# The topology of determinant-one matrix representations

Let \(R\) be a commutative topological ring, \(n\) a finite index type with
decidable equality and \(X\) a topological space. Suppose
\(f:X\to\mathrm{GL}_n(R)\) is a topological embedding and every \(f(x)\)
has determinant one. `MatrixEmbeddingDetOneStatement` asserts that the map
from \(X\) to the space of matrices given by the entries of \(f\) is a
topological embedding.

## Proof

The topology on the units of \(M=\mathrm{Mat}_n(R)\) comes from the
embedding into \(M\times M^{\mathrm{op}}\) that records a matrix and its
inverse (`Units.isEmbedding_embedProduct`). Write \(a:X\to M\) for the
underlying matrix of \(f\). This is continuous by `Units.continuous_val`.
Consider the continuous map
\[
  g:M\longrightarrow M\times M^{\mathrm{op}},\qquad
  A\longmapsto (A,\operatorname{op}(\operatorname{adj}(A))).
\]
Continuity of the second factor follows from `Continuous.matrix_adjugate`.
By `Matrix.GeneralLinearGroup.coe_inv` and `Matrix.inv_def`, the adjugate
of \(a(x)\) equals the underlying matrix of \(f(x)^{-1}\), since the
determinant is one. Hence \(g\circ a\) is the composite of two embeddings.
`IsEmbedding.of_comp` now gives the embedding of \(a\). This proves
`isEmbedding_val_of_det_eq_one` and the packaged result
`matrixEmbeddingDetOne`.

## Rational points

Take a Hausdorff topological ring whose underlying ring is a field \(F\),
an affine group scheme \(G\) over \(F\), and a representation
\(\rho:G\to\mathrm{GL}_N\) that is a closed immersion. Suppose the
determinants of its rational matrices are all one.
`isClosedEmbedding_rationalMatrix` gives a closed embedding of the rational
points with their canonical topology into \(\mathrm{GL}_N(F)\). Applying
the preceding result gives `isEmbedding_rationalMatrix_val`. In particular,
one can check continuity of a parametrization of \(G(F)\) by checking the
entries of its matrices.
