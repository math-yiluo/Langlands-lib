# Compact-finite vectors in a unitary representation

`dense_finiteVectors_of_compact_unitary` proves the density conclusion of
compact Peter–Weyl theory for continuous unitary Hilbert representations.
The proof uses the compact self-adjoint spectral theorem.

For a nonzero vector \(w\), average the operator
\(v\mapsto\langle \pi(k)w,v\rangle\pi(k)w\) for Haar measure on the compact
group, with the inner product complex-linear in the second variable.
The integrand is continuous into the closed subspace of compact
operators and each operator has rank at most one. Left invariance of
Haar measure and unitarity give an intertwiner. Its quadratic form at
\(v\) is the integral of \(|\langle\pi(k)w,v\rangle|^2\), so the operator
is symmetric and its value at \(w\) is nonzero.

Each nonzero eigenspace is finite dimensional and invariant under the
group. If \(w\) is orthogonal to the compact-finite vectors, its image
under the averaging operator is orthogonal to every nonzero eigenspace
by symmetry. The image is also orthogonal to the kernel. The compact
self-adjoint spectral theorem forces that image to vanish. This proves
that the closure of the compact-finite vectors has zero orthogonal
complement.

For a topologically irreducible representation, the finite-dimensional
orbit span of any nonzero compact-finite vector is closed and invariant.
It is therefore the whole space, giving
`finiteDimensional_of_compact_unitary_irreducible`.
