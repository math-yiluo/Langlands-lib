# Compact central translation of the Harris real tests

The compact centre is represented by the intersection of the centre of the
real group with the kernel of the square of the multiplier. In each Harris
matrix chart, `centreMatrixScalar` reads the diagonal entry of a compact
central element. `pointMatrices_centreNormOne` shows that the whole matrix is
that scalar times the identity by commuting it with arbitrary matrices in
the chart. The similitude relation then identifies the squared complex
modulus of the scalar with the real multiplier. The multiplier is
nonnegative and its square is one, so it equals one in every chart.

Multiplication by such an element scales each place matrix by a nonzero
scalar of modulus one. Semisimplicity is preserved by scalar multiplication.
The characteristic polynomial is obtained by scaling the roots, with their
multiplicities. Their squared moduli are preserved, which gives the
equivalence of the ellipticity conditions. The sign formulas count roots
with their multiplicities and, for the real centralizer sign, impose a
condition on the signature form on the corresponding eigenspace. Scaling the
matrix and the eigenvalue by the same nonzero scalar preserves the eigenspace
and hence that condition. This proves invariance of `compactFormSign` and
`centralizerSign`.

These are matrix consequences of the Harris charts used to handle central
translation on the real side of Kottwitz's stable orbital comparisons in
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §§3–4, pp. 659–660.
