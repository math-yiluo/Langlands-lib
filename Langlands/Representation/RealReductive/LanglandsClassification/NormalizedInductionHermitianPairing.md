# Hermitian pairing of normalized induced representations

## Statement

Let \(P\) be a parabolic of an inner-type real reductive group, let \(\sigma\) be an
irreducible unitary representation of its zero Levi subgroup, and let \(\nu\) be a
complex split parameter. The Hilbert spaces of the normalized inductions
\(\pi_\nu\) and \(\pi_{-\bar\nu}\) are canonically identified in the compact
picture. The statement `NormalizedInductionHermitianPairingStatement` gives a
complex-linear isometric equivalence \(e\) between them such that
\[
  \big\langle e(\pi_\nu(g)x),\, \pi_{-\bar\nu}(g)y\big\rangle
  = \langle e x,y\rangle .
\]
It assumes `InductionBasicStatement` and
`NormalizedInductionSmoothComparisonStatement`.

## Proof

The compact restrictions lie in the same closed subspace of \(L^2(K)\) for
every parameter. On this subspace \(K\) acts by left translation. Admissibility
identifies the Harish-Chandra space at zero with the compact-finite space, so
the compact restrictions of Harish-Chandra vectors at both parameters have
smooth representatives at zero.

At a point \(ks\), with \(k\) in the maximal compact subgroup and \(s\) in the
inducing subgroup, smooth covariance determines the two section values from
their compact restrictions. The two inducing scalars at \(\nu\) and
\(-\bar\nu\) contribute the same factor to the inner product as the inducing
scalars at zero. Integrating over the compact subgroup gives the translated
pairing at zero, where normalized induction is unitary. Density of the
Harish-Chandra spaces extends the identity to the Hilbert spaces.

## Source

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV, Corollary
4.7(1) and the following remark, printed p. 85. The proof above derives the
same identity by comparing with the unitary representation at zero.
