# The central projection of a Lie algebra with central radical

Let \(L\) be a finite-dimensional Lie algebra over a characteristic-zero
field with solvable radical equal to its center \(Z\). Central elements
act trivially by the adjoint representation, and the Cartan criterion
places the Killing radical inside the solvable radical. Hence the
Killing radical equals \(Z\).

The Killing orthogonal of the derived ideal \([L,L]\) is also \(Z\).
If \(x\) is orthogonal to all commutators, invariance of the Killing
form makes \([x,y]\) Killing-orthogonal to \(L\) for every \(y\).
Thus the image of \(\operatorname{ad}(x)\) is central, and
\(\operatorname{ad}(y)\operatorname{ad}(x)=0\) for every \(y\). The
trace formula for the Killing form puts \(x\) in the Killing radical.

Complete reducibility of the adjoint module gives an ideal complementary
to \(Z\), since the center acts by zero. Every commutator belongs to that
ideal, so \([L,L]\) meets \(Z\) trivially. The dimension identity for
Killing orthogonals then gives \(L=Z\oplus[L,L]\). The linear map
`centerDerivedProjection` takes the central component of this direct
sum. Lie algebra automorphisms preserve the derived ideal, so any such
automorphism fixing \(Z\) pointwise preserves the projection.
