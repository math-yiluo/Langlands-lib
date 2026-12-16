# The twisted adjoint determinant in the split elliptic chart

`Langlands.Endoscopy.Real.realEllipticDenominator` proves
[`RealEllipticDenominatorStatement`](RealEllipticDenominatorStatement.md).
For every \(a\in(\mathbb C^\times)^{m+1}\), conjugation by the twisted
operator \(A(a)\) preserves the strictly lower triangular skew space
\(\mathfrak u=\texttt{lower}\ m\), and
\[
 \det\bigl(1-\operatorname{Ad}(A(a))|_{\mathfrak u}\bigr)=
 \prod_{0\le i<j<m}(1-a_j/a_i)(1-(a_i a_j)^{-1})
 \prod_{0\le i<m}(1-a_i^{-2}).
\]

## A basis from independent entries

Write \(L_i,R_i\) for the two axes in plane \(i\), with the distinguished
plane \(*\) last. The order `position` lists the left axes in plane order
and then the right axes in reverse plane order. Write \(\bar r\) for the
axis opposite \(r\) in its plane. The skew relation reads
\(X_{rc}=-X_{\bar c,\bar r}\).

For each \(i<j\), including \(j=*\), `coords` selects the two entries
with column \(L_i\) and row \(L_j\) or \(R_j\). Equivalently, the column
precedes both the row and its opposite (`pos_root` and `has_root`).
To prove injectivity, `coords_injective` checks the entries of a matrix
whose selected entries vanish. Triangularity handles entries on or above
the diagonal. Below it, compare \(c\) with \(\bar r\). If \(c<\bar r\),
the entry is selected. If \(c>\bar r\), the reflected entry is selected,
since opposite positions sum to \(2m+1\). Equality puts the entry on the
antidiagonal, where the skew relation gives \(2X_{rc}=0\).

For each selected position, `vector` forms
\(E_{rc}-E_{\bar c,\bar r}\). Both terms lie below the diagonal. Their
difference satisfies the skew relation, and the reflected position is never
selected. Thus `coords_vector` gives the corresponding coordinate unit.
Linear combinations give surjectivity and `rootBasis` is the basis obtained
from this coordinate isomorphism.

## Conjugation and the two kinds of blocks

Let \(\sigma\) exchange \(L_*\) with \(R_*\) and fix all other axes.
Put \(w(L_i)=a_i\) and \(w(R_i)=a_i^{-1}\). The exchange precedes scaling,
so `action_single` gives \(A(a)e_r=w(\sigma r)e_{\sigma r}\).
Applying the conjugate of a matrix unit to \(A(a)x\) gives
\[
 \operatorname{Ad}(A(a))E_{rc}=
 \frac{w(\sigma r)}{w(\sigma c)}E_{\sigma r,\sigma c}.
\]
The reflected unit has the same multiplier because \(\sigma\) commutes with
opposition and opposite weights are reciprocal. Hence `adjoint_basis` sends
each basis vector to a multiple of one in the same pair of planes.
Expanding an arbitrary element in this basis proves `stable`.

In the row order \(L_j,R_j\) for each pair, `matrix_difference` expresses
\(1-\operatorname{Ad}(A(a))\) as a block diagonal matrix. The two forms of
its blocks are
\[
 B_{ij}=\begin{pmatrix}1-a_j/a_i&0\\0&1-(a_i a_j)^{-1}\end{pmatrix}
 \quad(j<m),\qquad
 B_{i*}=\begin{pmatrix}1&-a_*/a_i\\-a_*^{-1}/a_i&1\end{pmatrix}.
\]
`det_ordinary` and `det_last` apply `Matrix.det_fin_two`. In the second
block the product of the off-diagonal entries is \(a_i^{-2}\), so the
last coordinate cancels. `LinearMap.det_toMatrix`, `Matrix.det_blockDiagonal`
and `Fintype.prod_sum_type` give the two products. No regularity hypothesis
is needed. For \(m=0\) the basis is empty and the determinant is one.

## Source context

The even orthogonal outer action occurs in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3)
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The calculation specializes the determinant in Kaletha–Mezo,
[(6.9.5), p. 72, Lemma 6.10.2, pp. 75–77, and (6.10.3), p. 80](https://arxiv.org/abs/2605.06922v1)
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`),
using the lower triangular convention of the statement. The proof concerns
this determinant alone. The character relation also involves the pairing,
chamber and sign comparisons.
