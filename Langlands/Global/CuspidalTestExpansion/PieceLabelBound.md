# Subunitarity of the transported affine label of a Bruhat piece

Take a standard Bruhat piece over a number field in universe zero, with
indices \(I,J,I_1,J_1\) and \(J_1\le J\). Let \(w\) be its Weyl element
and use a retraction of \(P_{J_1}\) onto its Levi. Assume \(w\) sends
the simple roots in the inducing index \(I\) to positive relative roots.
Suppose the real part of a raw inducing exponent \(\eta\), after
subtracting the half modulus parameter \(\rho_{I_1}\) and restricting to
\(A_{I_1}\), equals a finite linear combination of the restrictions of
simple roots in \(I\), with nonpositive real coefficients.

`PieceSeriesExponentBoundStatement` says that the affine label of the
Bruhat contribution at each imaginary inducing parameter has norm at
most the half modulus of \(P_J\) at every dominant positive point of
\(A_J\). `pieceSeries_exponentBound` proves the implication.

The restriction of the spectral slope to \(A_J\) is a pullback along a
single homomorphism \(A_J\to P_I\), so it has zero real part at imaginary
parameters. The conjugation of the smaller Levis carries the central
split component of the target to that of the source. Composing with
the nested split inclusion gives a map \(A_J\to A_{I_1}\).
After embedding both split components in the maximal split torus, the
map agrees with inverse conjugation by the representative of \(w\).
The proof checks this on the actual morphisms by composing with the
torus embedding into the ambient group. Thus each restricted source
root is carried to the restriction of its Weyl image, with its
coefficient unchanged. These coefficients and the positivity of the
images give the norm bound after restoring \(\rho_J\).

This is the transport and sign computation in Lapid, *On the
asymptotic inner product of truncated Eisenstein series*, (13) and
Lemma 6, printed p. 322. The input concerning the real source
exponent is the sign expression used in that lemma.
