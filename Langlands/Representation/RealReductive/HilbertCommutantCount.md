# Counting orthogonal summands by the commutant

`HilbertRepresentation.commutant` is the complex algebra of bounded linear
operators that commute with every group operator. It is the centralizer of the
image of the action inside the algebra of bounded endomorphisms.

`HilbertRepresentation.isOrthogonalSumOf_of_finrank_commutant_le` takes a finite
family of nonzero Hilbert representations with equivariant isometric inclusions
into a unitary Hilbert representation. The images must be pairwise orthogonal
and their sum must cover the ambient space. A bound on the complex dimension of
the commutant by the size of this family suffices to prove that every summand
is topologically irreducible.

The orthogonal projections onto the images belong to the commutant by
unitarity. Acting on any one image extracts its coefficient in a linear
combination of the projections, so they are linearly independent. The
dimension bound makes them a basis. For a nonzero closed invariant subspace of
a summand, the projection onto its image in the ambient space also belongs to
the commutant. Its restriction to the summand is scalar, and it fixes a
nonzero vector, so it fixes the whole summand.

This is the Hilbert space argument for the dimension count used by Shelstad,
*Orbital integrals, endoscopic groups and L-indistinguishability for real
groups* (1983), §3.7, printed pp. 3.19–3.21. The theorem uses the dimension
bound and the decomposition as hypotheses. Source
`shelstad-1983-orbital-integrals-realgroups` has SHA-256
`4ef2add05bf7e73cc0c46f44cf9117c486a9019a677cb89e7ce981dc15974700`.
