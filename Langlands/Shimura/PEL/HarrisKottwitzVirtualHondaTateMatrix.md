# Prime-local matrix twist of finite-field Frobenius

`VirtualMatrixTwistStatement` starts with an abelian scheme \(A\) over a
finite field, a prime \(p\) and an invertible matrix \(T\) of size \(m\)
over \(\mathbf Z_{(p)}\). It asks for an abelian scheme \(P\) over the
same field, a unit \(u\) of its prime-local endomorphism ring and a rational
algebra isomorphism
\[
  \operatorname{End}^0(P)\simeq M_m(\operatorname{End}^0(A)).
\]
Under this isomorphism the composite of the field Frobenius of \(P\)
followed by \(u\) must have entries \(T_{ij}\operatorname{Frob}_A\),
using the inclusion into the rationals for the scalars.

The intended construction takes the power of \(A\) with coordinates from
`VirtualPowerCoordinatesStatement` and uses naturality of Frobenius.
Only the endomorphism algebra identification and the displayed type of
element are required. The statement supplies the finite-field part of the
matrix construction before passing to a geometric base.
