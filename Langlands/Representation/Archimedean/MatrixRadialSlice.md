# The matrix radial formula on a Cartesian slice

Let \(\chi\) be a smooth homomorphism from a finite-dimensional real vector space,
written additively, to a real Lie group \(G\). Fix \(a \in G\) and an isomorphism
from the complexified Lie algebra of \(G\) to \(\prod_{v\in B}\mathfrak{gl}_n(\mathbb C)\),
where \(B\) is finite and \(n\) is the common matrix size. For a block \(v\) and a diagonal
entry \(i\), let \(L_{vi}\) be the corresponding entry of the complexified
tangent of \(\chi\). The coordinate functions along \(y \mapsto a\chi(y)\) are
prescribed as \(A_{vi}(y)=c_{vi}\exp L_{vi}(1\otimes y)\).

`MatrixRadialSliceStatement` assumes that the coordinates in each block are
pairwise distinct at the point of the germ. It also assumes the scaled adjoint
relation \(A_{vj}\operatorname{Ad}(a\chi(y))E_{vij}=A_{vi}E_{vij}\) near that
point, where the matrix unit is transported through the inverse Lie algebra
isomorphism. The direction \(d_{vi}\) in the complexified parameter space
maps to \(E_{vii}\). Write \(D_{vi}\) for its directional derivation on smooth
germs and \(\Delta=\prod_v\det(\operatorname{Vandermonde}(A_v))\).

For a smooth compactly supported test that is conjugation invariant near each
slice point in a neighborhood, let \(T(u)\) be the germ of its right
enveloping derivative along the slice. For the image \(C_{vr}\) of the
block Gelfand element and the polynomial symbol \(q_r\) of
`matrixRadialPolynomialSymbol`, `matrixRadialSlice` proves
\[
\Delta\,T(C_{vr})=q_r(D_{v\bullet})\bigl(\Delta\,T(1)\bigr).
\]

The proof applies `matrixProductRadialFormula` to the composition of \(T\)
with the enveloping map from the product of matrix Lie algebras. Distinct
coordinates make each relevant difference a unit of the germ algebra.
The exponential chain rule gives the Euler derivative of each coordinate,
and `rightEnvelopingSliceEvaluation_directional` supplies the diagonal
generator identity. `harishChandraRadialConjugationTrace` gives the twisted
trace pointwise. The scaled adjoint relation then gives the coordinate
multipliers on the two sides.
