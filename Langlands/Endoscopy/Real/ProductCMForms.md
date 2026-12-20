# Invariant forms for the finite rows

The finite coordinates of `ProductCMFinite` admit explicit invertible
Gram matrices for the sign prescribed by the row. This is a calculation
in the diagonal model of `ProductFiniteModel`. No irreducibility or
uniqueness of the sign is assumed.

## Reciprocal coordinates

`CM.Matching` consists of an involution $m$ on the coordinate indices and
nonzero coefficients $b_i$ such that, for a common sign $\epsilon=\pm1$,

$$
  \chi_i\chi_{m(i)}=1,\qquad b_{m(i)}=\epsilon b_i.
$$

`Matching.gram` places $b_i$ in entry $(i,m(i))$ and zero elsewhere.
It is the product of an invertible diagonal matrix and a permutation
matrix. If $A$ is the diagonal matrix of character values then
$A^t B A=B$ by the first identity and $B^t=\epsilon B$ by the second.
Evaluating on the Weil group by `artin` and acting trivially on the
Deligne factor gives `Matching.matrixParity`. The matrix criterion
`Parameter.parityMatrix` converts this to `Parameter.HasParity` with
untwisted conjugation. Over the complex numbers a skew-symmetric form is
alternating.

## Choice of form

* A line has a character of square one by `Family.rowDet_sq`. Pair its
  coordinate with itself with coefficient one.
* On a split orthogonal plane the determinant is trivial. Interchange the
  two coordinates with both coefficients one.
* On a nonsplit orthogonal plane write $\eta$ for the determinant.
  `LocalPair.twist` and `LocalPair.det` give $\chi_1=\chi_0\eta$ and
  $\chi_0\chi_1=\eta$. Cancellation yields $\chi_0^2=1$, and
  $\eta^2=1$ gives $\chi_1^2=1$. Use the identity matrix.
* On a symplectic plane the determinant is trivial by `inversePair_det`.
  Interchange the coordinates with coefficients $1,-1$.

`Family.matching` makes these choices and `Family.parity` proves the
result for every row. The image of the whole formal sum under a marked
endoscopic embedding is a separate condition in `ProductGlobalization`.
