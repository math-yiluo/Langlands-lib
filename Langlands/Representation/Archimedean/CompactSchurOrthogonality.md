# Schur orthogonality for a compact unitary action

For a unitary representation with continuous orbit maps on a Hilbert space,
`compactRankOneIntertwiner` integrates the rank-one operator
`x ↦ ⟪ρ(k)u, x⟫ ρ(k)v` over Haar probability. Left translation and preservation
of the inner product imply that the average commutes with the action. Its
matrix entries are integrals of products of two matrix coefficients.

On a finite-dimensional irreducible representation, Schur's lemma makes the
average a scalar. Its trace is the integral of `⟪ρ(k)u, ρ(k)v⟫`, so the scalar
is `⟪u, v⟫ / dim E`. For coefficients of two irreducible subrepresentations of
a common Hilbert representation, a nonzero pairing would give a nonzero
matrix entry of the commuting average between the two spaces. The average
for the swapped vectors is its adjoint. The isometric intertwining theorem
then gives unitary equivalence of the two spaces. This proves vanishing for
inequivalent irreducible subrepresentations.

This implements the averaging proof of A. W. Knapp, *Representation Theory of
Semisimple Groups* (1986), Corollary 1.10, printed pp. 15–16. Source ID
`knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
