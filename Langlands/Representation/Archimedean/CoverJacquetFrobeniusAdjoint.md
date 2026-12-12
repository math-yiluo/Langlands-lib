# The compact-finite adjoint of the covered Frobenius embedding

For a minimal parabolic pair on a finite central cover, let \(B\) be the
injective Frobenius map from the compact-finite smooth module \(V\) of an
irreducible unitary admissible representation into the compact-finite
induction picture \(W\). Write \(j\) for the inclusion of \(V\) in the
unitary Hilbert space and \(\nu\) for probability Haar measure on the lifted
maximal compact.

`CoverJacquetEigenquotient.frobeniusAdjoint` is the complex-linear map \(A\)
characterized by

\[
  \langle jAw,jv\rangle = \int \langle w(k), (Bv)(k)\rangle\,d\nu(k).
\]

The compact picture injects into Haar \(L^2\), so the right-hand side is an
inner product there. With the convention that the inner products are linear
in their second argument, both sides give conjugate-linear maps to the
algebraic dual of \(V\). Unitarity and left invariance of Haar make the two
maps equivariant for the contragredient action. Their images consist of
finite vectors, since each orbit span lies in the image of a finite-dimensional
orbit span. Both images separate points by positivity, using \(jv\) and \(Bv\)
to test \(v\) in the respective pairings.

`KFiniteDual.mem_of_separating` and compact admissibility identify both images
with the compact-finite dual of \(V\). Composing the Haar pairing map with the
inverse of the Hilbert pairing identification gives \(A\). The declarations
`inner_frobeniusAdjoint`, `frobeniusAdjoint_compact`, and
`frobeniusAdjoint_surjective` give its pairing identity, compact equivariance,
and surjectivity.

This is the compact algebraic step toward the minimal principal-series
quotient used in the proof of Theorem 11.5. [Bernstein–Krötz, §11.3, p. 49](https://arxiv.org/abs/0812.1684v3)
