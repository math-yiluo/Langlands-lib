# Fourier transformation and dilation on extended Hermitian spaces

`PlaneWignerSpace` consists of the Wigner tests of `HermitianExtendedWigner`.
For every diagonal index $i$, `planeTriple` retains coordinate $i$ and the
hyperbolic plane, at both the real and finite places. `planePhaseTriple`
applies this projection to position and frequency.

`PlaneWignerCovariant` relates a permutation of tests to one permutation
of the phase space of triples. A witness is a permutation of the full
phase space which induces the given permutation on every projection and
preserves Wigner magnitudes when the test is transformed simultaneously.
Composition and inversion of witnesses give the corresponding laws for
covariance. This allows the same reduction on triples to control each
diagonal coordinate.

For symmetric unit coefficients, Fourier inversion and symmetry of the
pairing give reflection as the square of the transform. Hence the cube
supplies its inverse. `phaseWigner_fourier` gives covariance for the
rotation $(x,y)\mapsto(-y,x)$ since the residual phase has modulus one.

For an involution of the second kind, the exponent in `adelicPlaneDilation`
is half the real dimension. Under a positive real stretch its squared
normalizing factor cancels the Haar Jacobian in `phaseWigner_change`.
The pairing is unchanged by opposite stretches of position and frequency.
The resulting Wigner identity transports decay by the maximum of $1,t,t^{-1}$,
while the finite coordinates stay fixed. The inverse dilation uses $t^{-1}$,
and the phase permutation scales real position by $t^{-1}$ and real frequency
by $t$. Both permutations commute with projection to triples.
