# The reciprocal torus in an odd special orthogonal group

`Langlands.Endoscopy.Real.realEllipticComponent` proves
[`RealEllipticComponentStatement`](RealEllipticComponentStatement.md).
For a finite set \(I\) and \(c\in\mathbb C^\times\), the diagonal actions
\[
  D(a)\colon ((x_i,y_i)_{i\in I},z)\longmapsto
  ((a_i x_i,a_i^{-1}y_i)_{i\in I},z)
\]
are precisely the determinant-one isometries of `quadratic I c` that
commute with every \(D(b)\). The equality is between sets of functions on
`OddSpace I`.

## Why commutation forces diagonality

`axes` lists the coordinates by `Option (I ⊕ I)`, with `none` for the
last line. In these coordinates `axes_diagonal` gives the multipliers
\(a_i,a_i^{-1},1\). For any two distinct axes, `separate_axes` takes one
ordinary coordinate involved in the pair and sets its parameter to \(2\),
leaving all others at \(1\). The two multipliers are distinct even if
both axes lie in that plane, since \(2\ne 2^{-1}\).

Let \(F\) be the matrix of a commuting linear equivalence in these
coordinates. Applying the commutation identity to the \(j\)-th basis
vector and reading its \(i\)-th coordinate gives
\[
  \lambda_j(a) F_{ij}=\lambda_i(a) F_{ij}.
\]
For \(i\ne j\) take the separating parameter just constructed. Then
\(F_{ij}=0\). In `commuting_diagonal`, multiplication by this diagonal
matrix gives the action on every vector.

## Recovering the torus parameters

`preserves_iff` gives preservation of the bilinear form `form c`.
On plane \(i\), the two coordinate vectors pair to \(1\). If their
multipliers are \(p_i,q_i\), their images pair to \(p_iq_i\), so
`reciprocal_of_isometry` gives \(p_iq_i=1\). Each pair therefore defines
a unit with value \(p_i\) and inverse \(q_i\).

Writing \(d_*\) for the last multiplier, `det_on_axes` uses invariance
of determinant under conjugation and the diagonal determinant formula
to give
\[
  \det F=d_*\prod_{i\in I}p_iq_i=d_*.
\]
The determinant-one hypothesis fixes the last line pointwise. This also
covers \(I=\varnothing\), when the product is empty and only that line
remains. The calculation uses no division by \(c\).

Conversely, `diagonal_proper` constructs the linear equivalence with
inverse \(D(a^{-1})\). The two factors in each cross term of `form c`
acquire reciprocal scalars, and the final term is unchanged. Thus the
quadratic form is preserved. The same determinant formula gives one,
and commutativity of complex multiplication gives commutation on each
axis.

## Scope

This calculation is derived from the odd spaces of
[`RealEllipticInvolutionStatement`](RealEllipticInvolutionStatement.md).
The disconnected orthogonal setting comes from
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–196](https://arxiv.org/abs/2410.13504v3).
[Kaletha–Mezo, Lemma 6.10.1, p. 73](https://arxiv.org/abs/2605.06922v1)
uses a maximal torus in the comparison of elliptic classes. The result
here supplies the odd-space centralizer hypothesis of
`EllipticComponent.torus_centralizer`. The identification of the full
neutral component and the comparison of elliptic classes are separate.
