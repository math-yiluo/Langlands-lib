# The two symplectic determinants in sign block coordinates

`Langlands.Endoscopy.Real.realEllipticConnected` proves
[`RealEllipticConnectedStatement`](RealEllipticConnectedStatement.md).
For the ordinary planes with signs \(r\), put
\[
 D_r(a)=\prod_{k\in\mathrm{Roots}(r)}(1-\mathrm{values}(r,a,k)).
\]
The determinant of \(1-\operatorname{Ad}(a)\) is \(D_r(a)\) on the chamber
and \(D_r(a)D_r(a^{-1})\) on the Lie algebra modulo the torus.

## Two coordinate maps

In the block matrix
\[
 X=\begin{pmatrix}A&B\\ C&-A^t\end{pmatrix},\qquad B=B^t,\quad C=C^t,
\]
entries between planes of different signs vanish. The map `coords` reads
one entry per element of `Roots r`. For each \(i<j\) of equal sign it takes
\(A_{ji}\) and \(C_{ij}\), and for every \(i\) it takes \(C_{ii}\). Write
\(P(X)\) for the resulting function on `Roots r`.

Given such a function \(x\), `fill` constructs a chamber element \(F(x)\).
It fills the strict lower triangle of \(A\), puts zeros elsewhere in \(A\)
and throughout \(B\), and reflects the upper triangle of \(C\) across its
diagonal. It sets all disallowed entries to zero and supplies the block
\(-A^t\). Thus \(P(F(x))=x\) by `coords_fill`. For any chamber element \(X\),
we have \(P(X^t)=0\) by triangularity of \(A\) and vanishing of \(B\).

Transposition preserves the Lie algebra. The map `both` sends \(X\) to
\((P(X),P(X^t))\). It is onto since \(F(x)+F(y)^t\) maps to \((x,y)\).
Its kernel is the torus by `ker_both`. Indeed, the two components detect
both strict triangles of \(A\) and, by symmetry, all of \(C\) and \(B\).
The fourth block is determined by \(A\). Conversely, every selected entry
is off the diagonal of the full matrix, even \(C_{ii}\). This gives
`quotientChart` by the first isomorphism theorem. It also proves injectivity
of \(P\) on the chamber, since the only diagonal chamber element is zero.
Together with `coords_fill` this gives `chamberChart`.

## The diagonal operators

The ratio of the row and column weights in `coord_weight` is
\[
 \begin{array}{c|ccc}
 \text{entry} & A_{ji} & C_{ij}\ (i<j) & C_{ii} \\ \hline
 \text{ratio} & a_j/a_i & (a_i a_j)^{-1} & a_i^{-2}.
 \end{array}
\]
These are precisely `values r a`. Hence `coords_sub_adjoint` carries the
difference operator under \(P\) to `diagDiff r a`, multiplication in each
coordinate by one minus its ratio. On the second set of coordinates
`trans_adjoint` gives
\[
 (\operatorname{Ad}(a)X)^t=\operatorname{Ad}(a^{-1})X^t.
\]
Passing to representatives in `quotient_formula` therefore gives the product
of the two diagonal maps at \(a\) and \(a^{-1}\).

`LinearMap.det_conj` transports the determinants through the charts.
`LinearMap.det_pi` and `LinearMap.det_mulLeft` give the product of the
one-dimensional factors, and `LinearMap.det_prodMap` multiplies the two
chamber products on the quotient. No factor is divided out. The formulas
hold for singular elements and empty sign blocks. For \(m=0\) both products
are empty and both determinants are one.

## Source context

The chamber and quotient are the two connected-side determinant spaces in
Kaletha–Mezo, [§6.10, (6.10.2) and Lemma 6.10.2, pp. 74–77](https://arxiv.org/abs/2605.06922v1)
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The even orthogonal outer action and character identity occur in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3)
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The coordinate proof derives the two determinants directly in the sign block
model of the statement. Identifying this model with the root data of a given
endoscopic group and proving the character identity are separate questions.
