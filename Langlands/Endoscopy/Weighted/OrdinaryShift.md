# Ordinary charts related by rational conjugation

`LocalLieFamily.OrdinaryChart.atPoint` constructs an ordinary chart with a
prescribed diagonalizer of the distinguished representative. The centralizer
and the isomorphism with the reference torus come from `Diagonalizes.chart`.
Local torus duality supplies the duality map.

Suppose that the diagonalizer \(g\) in such a chart takes \(y_b\) to \(X\)
and \(n\cdot y_{b'}\) to \(Y\), where \(n\) is a rational Levi point and
both toral parameters are regular. `OrdinaryChart.shift` gives a chart for
the second origin with the same abstract torus, the same isomorphism over
the splitting field and the same duality map. If the original embedding
is \(j\), the new embedding and diagonalizer are
\[
 j'=\operatorname{Int}(n)^{-1}\circ j,\qquad g'=g n_K.
\]
Here `GeometricLie.rationalImage` gives \(n_K\) by extending coefficients.
It is Galois fixed and corresponds to the base change of the section \(n\).

Joint diagonalization identifies the centralizers of \(y_b\) and
\(n\cdot y_{b'}\). Transport along the inverse inner automorphism therefore
identifies \(j'\) with the centralizer inclusion at \(y_{b'}\) and preserves
maximality. Equivariance of scalar extension gives the new diagonalization.
Finally, inner automorphisms commute with base change, so the two factors
involving \(n_K\) cancel in \(\operatorname{Int}(g')\circ j'_K\).
This proves that the original torus isomorphism still gives the desired
conjugacy.
