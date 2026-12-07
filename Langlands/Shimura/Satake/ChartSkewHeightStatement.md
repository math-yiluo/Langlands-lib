# Height decomposition of skew upper triangular matrices

Let \(A\) have the \(E\)-algebra structure induced by the tower \(E\to K\to A\).
For a standard chart at \(p\), an entry \((i,j)\) above the diagonal has
height \(j-i\). At each height the supported matrices form a vector space over
\(\mathbf Q_p\), and `chartSkewHeight` is the subspace negated by the
transported involution. The antidiagonal reversal takes \((i,j)\) to
\((\operatorname{rev}(j),\operatorname{rev}(i))\), preserving height.

The statement identifies the skew strictly upper triangular matrices
homeomorphically with the product of those subspaces, by projection onto
entries of each height. Two matrices have equal projections at heights below
\(d+1\) if and only if their difference has `MatrixDepth (d + 1)`. The decomposition
comes from the entry formula of `UnramifiedChart.involution_eq` and the finite
product topology on the chart.
