# The matrix radial identity on a Harris Cartan slice

Let \(a\) be a point of the Harris norm-one group. Choose a complex matrix
basis at each real place in which \(a\) is diagonal, with entries \(c_{vi}\)
pairwise distinct within each block of the common size \(n\). Let \(K\)
be the kernel of the real tangent map \(\operatorname{Ad}(a^{-1})-1\).
The parameter map \(\chi\) on \(K\) is `subspaceParameterProduct`, and
the translated slice is \(y\mapsto a\chi(y)\).

`HarrisNormOneCartanRadialSliceStatement` identifies the slice matrices
as diagonal with entries \(A_{vi}(y)=c_{vi}\exp(L_{vi}(1\otimes y))\).
Here \(L_{vi}\) takes the \(i\)-th diagonal entry in block \(v\) after
the complexified slice tangent map and the chosen change of matrix basis.
The statement supplies directions \(d_{vi}\) in \(\mathbb C\otimes_{\mathbb R}K\)
whose tangent images are the corresponding diagonal matrix units.

At any parameter \(x\) where the entries are distinct within each block,
let \(T(u)\) be the germ at \(x\) of the right enveloping derivative by \(u\)
of a compactly supported smooth test restricted to the slice. The test
must be locally conjugation invariant near the slice points for parameters
in a neighborhood of \(x\). Write \(\Delta\) for the product of the
Vandermonde determinants of the coordinate germs \(A_{vi}\). For every
block \(v\) and every \(r\in\mathbb N\), the identity is
\[
  \Delta\,T(C_{v,r}) =
  q_r(\partial_{d_{v1}},\ldots,\partial_{d_{vn}})(\Delta\,T(1)),
\]
where \(C_{v,r}\) is the Gelfand element `Kostant.gel` transported to the
complex group enveloping algebra, and \(q_r\) is `matrixRadialPolynomialSymbol`.

The proof uses the matrix realization of tangent conjugation. A real
tangent vector fixed by \(\operatorname{Ad}(a^{-1})\) commutes with the
diagonal point and is therefore diagonal in the chosen bases.
`harrisNormOneCommutingSliceExponential` and `harrisNormOneCommutingSlice_add`
give the exponential coordinate formula and the additive group law.
The diagonal matrix units are fixed by the complex adjoint action.
`Langlands.Algebra.BaseChangeEigenvectors.ker_baseChange` lifts them
through the base change of \(K\). Multiplication by the slice matrices on
the two sides of each matrix unit gives the scaled adjoint relation used
in `matrixRadialSlice`, which supplies the germ identity.
