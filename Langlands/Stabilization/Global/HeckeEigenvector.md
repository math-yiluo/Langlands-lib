# Detection by smooth elliptic eigenvectors

`AdaptedFrame.exists_detectingEigenvector` concerns a norm-preserving
adelic representation with continuous orbits at infinity. Let \(Y\) be a
closed complex subspace stable under the infinite factor. One intended
example is the subspace of a constituent fixed at a prescribed finite
level. `SignedAction` means that the central signed sum of squares acts
by a single complex scalar on the ambient smooth vectors in \(Y\).
This is the condition on one element of the centre in
`HasInfinitesimalCharacter`.

Under these assumptions, for every nonzero \(w\in Y\) the theorem produces
a unit vector \(y\in Y\) with \(\langle y,w\rangle\ne0\). This \(y\) is
smooth at infinity and satisfies the strong eigenvector equation for
`ellipticVector` of the adapted frame.

The proof refines the finite-dimensional spectral argument of
`DiscreteEigenrowDensity` and `StrongElliptic` by keeping track of the
pairing with \(w\).

1. Apply `dense_compactSmoothSet` to the open set of vectors pairing
   nontrivially with \(w\). Project the finite-dimensional compact orbit
   span of such a vector onto \(Y\). The projection commutes with the
   infinite action, so its image is smooth and compact-invariant.
   Self-adjointness of the projection preserves the pairing with \(w\).
2. On this image the derivatives along the compact directions preserve
   the space by `compact_direction_mem`. Expand the signed sum using
   `SmoothVectorManifold.envelopingAction_ι_tmul` and apply `SignedAction`.
   This gives stability under the full elliptic operator.
3. The row and moving-slot formulas for `ellipticValue` show that this
   operator is symmetric. Its eigenspaces span the finite-dimensional
   space. If every eigenvector were orthogonal to \(w\), the whole space
   would be orthogonal to \(w\). Normalize an eigenvector with nonzero
   pairing inside its eigenspace.

The result needs no eigenvalue count and makes no quantitative claim
about the eigenvalue.
