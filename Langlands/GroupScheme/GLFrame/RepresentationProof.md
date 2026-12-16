# Affine fppf coordinates for frames

`Langlands.GroupScheme.GLFrame.representation` proves `RepresentationStatement`.
For any commutative ring \(R\) and finite projective \(R\)-module \(M\) of
constant stalk rank \(r\), it constructs an \(R\)-algebra \(A\) of finite
presentation, faithfully flat over \(R\), and natural bijections
\[
  \operatorname{Hom}_{R\text{-alg}}(A,S)
   \simeq \operatorname{Isom}_S(S^r,S\otimes_R M).
\]
The construction in `GLFrame.Presentation` uses the two inverse maps of a
frame and a finite free module containing \(M\) as a direct summand.

## The equations and their points

Finite generation gives a surjection \(p:R^n\to M\), and projectivity gives
a section \(i\). Write \(E\) for the matrix of \(ip\). Since \(pi=1_M\),
we have \(E^2=E\). The algebra `Coord E r` is the polynomial algebra on the
entries of matrices \(X\) of size \(n\times r\) and \(Y\) of size
\(r\times n\), modulo the entries of
\[
  XY-E,\qquad YX-1_r.
\]
Both the variables and the relations form finite families, giving `fp`.
The lemma `solution` identifies vanishing of the relations under polynomial
evaluation with the two matrix equalities. Thus `points` identifies maps
from the quotient to \(S\) with solutions `Pair` over \(S\). Values on the
variables determine the map uniquely.

`Splitting.base` extends the splitting to \(S\), using
`TensorProduct.piScalarRight` to identify \(S\otimes_R R^n\) with \(S^n\).
The matrix of the resulting projector is the entrywise image of \(E\),
as seen by applying it to the coordinate vectors. Suppressing the scalar
extension in the notation, `Splitting.equiv` sends a frame \(x\) to
\((ix,x^{-1}p)\). In the other direction the maps \(pX\) and \(Yi\) are
mutual inverses by the equations and the consequences \(EX=X\), \(YE=Y\).
These constructions invert each other. In particular, `Pair.extY` uses
that if two solutions have the same \(Y\), then
\(X=X(YX')=(XY)X'=EX'=X'\).

## Change of test algebra

For a map \(g:S\to T\), `restrict_inverse_vector` evaluates the inverse
of the restricted frame on \(1\otimes m\). The scalar extension comparison
sends this tensor to \(1\otimes(1\otimes m)\). Applying the extended inverse
and identifying the free module with \(T^r\) gives the entrywise image
under \(g\) of \(x^{-1}(1\otimes m)\). Transporting along `test_comp` gives
this identity for `restrictAlg`. Taking \(m=p(e_j)\) computes column \(j\)
of \(Y\). Postcomposition on algebra maps also applies \(g\) entrywise to
\(Y\), so `Pair.extY` gives `natural` for the full bijection.

## Flatness and the fibres

`Pair.lift` solves the lifting problem over any \(R\)-algebra \(B\) with
ideal \(I\) satisfying \(I^2=0\). Choose arbitrary lifts \(X_0,Y_0\) of a
solution over \(B/I\) and put \(U=EX_0\), \(V=Y_0E\). These still reduce
to the prescribed matrices. Each entry of \(E-UV\) and of \(1-VU\) belongs
to \(I\), so both differences have square zero. Since \(EU=U\) and \(VE=V\),
expansion gives
\[
  2UV-(UV)^2=E,\qquad 2VU-(VU)^2=1.
\]
Consequently \((U+U-UVU,V)\) solves the equations over \(B\). Reduction
recovers the specified solution by equality of the second matrices.
Through `points` this proves formal smoothness by
`Algebra.FormallySmooth.of_comp_surjective`. Finite presentation gives
smoothness, hence flatness by `Algebra.Smooth.flat`.

Finally `Module.rankAtStalk_eq` and the rank hypothesis give dimension
\(r\) for \(\kappa(\mathfrak p)\otimes_R M\) over every residue field.
A choice of linear isomorphism from \(\kappa(\mathfrak p)^r\) gives an
algebra map \(A\to\kappa(\mathfrak p)\) by `residue_point`. Its kernel is
prime and contracts to \(\mathfrak p\). Surjectivity on prime spectra and
flatness give faithful flatness. The proof allows rank zero and the zero
ring.
