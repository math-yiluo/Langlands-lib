# Norm-one wave-packet support by enveloping adjunction

Fix a connected reductive group over a number field with a closed matrix
embedding, a smooth archimedean structure and its adelic differential
commutator. The packet map is complex linear from smooth compactly supported
spectral tests on \(\mathbb R^n\) to smooth rational-invariant adelic
functions. Its values and the fixed smooth rational-invariant test \(g\)
are invariant under the positive split centre. The central orbit of \(g\)
is finite-dimensional. For each packet and each pair of archimedean
enveloping operators, the product of the differentiated packet and the
conjugate of the differentiated test is integrable on the norm-one
rational quotient for quotient Haar.

The monic identity for packets has leading term \(P(\kappa^r a)\) and lower
terms \(z_j P(\kappa^j a)\) for \(0 \leq j < r\), where \(P\) is the packet
map, the \(z_j\) belong to the enveloping centre and \(\kappa\) is a
nonconstant complex-valued affine function in the real spectral
coordinates. The theorem supplies an open dense set of spectral parameters
on which supported tests have absolutely convergent zero pairing with \(g\).
The pairing is at the identity central slice.

The proof uses the range of `adelicCenterOrbitMap` for the finite-dimensional
test space \(V\). Central derivatives preserve split-centre invariance,
and composition of enveloping operators gives mixed integrability against
every vector in \(V\). The formal adjoint of each \(z_j\) again belongs to
the centre and gives an endomorphism of \(V\). The linear map on spectral
tests with values in \(V^*\) sends \(a\) to the complex conjugate of
the pairing of \(P(\overline a)\) against each vector of \(V\).
Using `splitCentreEnvelopingPairing` to transpose the \(z_j\) gives the
recurrence for this map with multiplier \(\overline\kappa\).
`monicWavePacketSupport` yields an open dense complement of finitely many
fibres of \(\overline\kappa\). Conjugating a spectral test preserves its
support, so the resulting vanishing applies to the original pairing with
\(g\).

This is the adjunction step of P. Delorme, *On the spectral theorem of
Langlands*, Advances in Mathematics 426 (2023), 109107, Lemma 7.4,
journal pp. 31–32, in the form of a monic packet identity. The open dense
vanishing set is used in the tested limit of Lemma 7.5.
