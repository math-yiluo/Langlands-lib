# Spectral conjugacy in a definite unitary group

For a unitary matrix, its Hermitian real and imaginary parts
commute. The orthogonal direct sum of their joint eigenspaces
therefore gives an orthonormal eigenbasis for the unitary matrix.
The characteristic polynomial records the eigenvalues with
multiplicity. Matching the two eigenvalue lists by a permutation
and reindexing one of the bases produces a unitary intertwiner.
Conjugation by this intertwiner identifies the two points in the
definite unitary group.

This is the finite-dimensional spectral comparison used to identify
definite centralizer models with matching characteristic polynomials.
The proof uses the simultaneous spectral decomposition for commuting
symmetric operators in `Mathlib.Analysis.InnerProductSpace.JointEigenspace`.
