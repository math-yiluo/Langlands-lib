# Homogeneous coordinates on the split quotient

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1, pp. 8–9, uses the quotient
\(\mathfrak c=\operatorname{Spec}(k[\mathfrak t]^W)\) with the action induced
by dilation on \(\mathfrak t\). The published text has literature ID
`ngo-2010-fundamental-lemma-published` and SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## Coordinates

`toralCoordinates k B` uses scalar extension of the lattice basis \(B\)
followed by the symmetric algebra equivalence with a polynomial algebra.
`toralCoordinates_linear` follows by applying that equivalence to the
extended basis vectors. Thus \(d(B_i)\) becomes \(X_i\).

For \(r=\operatorname{rank}_{\mathbb Z} X\), `ToralGenerators k P` consists
of an algebra isomorphism
\[
  F:k[T_i\mid i\in\mathrm{Fin}(r)]\longrightarrow k[\mathfrak t]^W
\]
and positive integers \(d_i\) such that \(F(T_i)\) has ordinary homogeneous
degree \(d_i\) in every lattice basis indexed by `Fin r`. The isomorphism
encodes both algebraic independence and generation. Homogeneity is an identity
in a polynomial algebra so the convention works also over a finite field.
A dilation by \(a\) gives the factor \(a^{d_i}\) on substitution. Variables
on the **quotient** therefore have weights \(d_i\), and those on the **cover**
have weight one.

`F.polynomial B i` is the polynomial for \(F(T_i)\) in the chosen lattice
coordinates. `polynomialJacobian` takes the determinant with components in
rows and variables of differentiation in columns. Applying this to the family
`F.polynomial B` gives `F.jacobian B`. The convention includes determinant one
in dimension zero. The substitution `F.change G` is \(F^{-1}\circ G\), so
it writes the generators of \(G\) as polynomials in those of \(F\).
`ToralGenerators.equiv_change` proves the substitution identity by cancellation.

## Existence

`ToralPolynomialityStatement` is the supporting invariant theory assertion
that such coordinates exist for every finite reduced based root datum on
finite free lattices over any field satisfying `GoodCharacteristic k b`.
The variable count uses the whole character lattice, even if the roots span
a proper subspace or there are no roots. In the latter case the invariant
algebra is the whole polynomial algebra and the linear variables have degree
one. The rank-zero convention uses an empty family. The statement is motivated
by descent of regularity from the polynomial algebra along the free inclusion
and homogeneous lifting of a basis of the cotangent space at the origin.
This module states the result and defines the coordinates. Chevalley
restriction from the full Lie algebra in Theorem 1.1.1 is a separate assertion.
