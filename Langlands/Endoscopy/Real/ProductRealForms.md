# Forms and determinants of the real rows

The prescribed models in `ProductGlobalization` give a line or a plane
for each row. `rowRep` chooses the matrices of `ProductRealRows`, and
`rowRep_class` identifies the resulting class with `realRow`. The two
requirements on these matrices come from the parity and determinant
conditions for the standard representations in `Parameter.ConjugateDuality`.

`realMark` sends an integral unit to the character of the real Weil group
trivial on the identity component and with that sign on the other
component. It is multiplicative in the sign and its values square to one.
On a line this character is the determinant. The identity matrix gives
a symmetric invariant form since the character squares to one.

For a plane of weight $k$, put $a=(-1)^k$. The angular character has value
$a$ at $-1$, and takes inverse values on conjugate arguments. In the
chosen basis, `RealPlane.form` is
$$
\begin{pmatrix}0&1\\a&0\end{pmatrix}.
$$
Its determinant is $-a$ and its transpose is $a$ times itself.
`RealPlane.parity` verifies invariance by matrix multiplication separately
on the two components. The even component acts diagonally by reciprocal
entries, and the odd component by an antidiagonal matrix with entries
$t$ and $t^{-1}a$. Thus the action has determinant one on the even
component and $-a$ on the odd component, as shown by `RealPlane.det`.

Under `Kind.Weight`, `rowRep_parity` gives an alternating form for the
symplectic rows and a symmetric form for all other rows. `rowRep_det`
identifies each determinant with `realMark` of the corresponding
`Kind.detSign`. Multiplication in `sumDet_assemble` then gives
`sumDet_realSum`, the character `realMark` of `Shape.eta`.
