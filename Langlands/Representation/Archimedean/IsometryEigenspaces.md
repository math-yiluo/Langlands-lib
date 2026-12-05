# Eigenspaces of a linear isometry

If a complex linear isometry maps a subspace onto itself, it preserves the
subspace and sends its orthogonal complement into its orthogonal complement.
The uniqueness of the orthogonal decomposition then shows that the orthogonal
projection onto that subspace commutes with the isometry.

Suppose a family of subspaces with orthogonal projections has dense algebraic
sum, and the isometry acts on them by pairwise distinct nonzero scalars. Each
projection intertwines the isometry with the corresponding scalar, so distinct
subspaces are orthogonal. Density implies that a vector with every projection
zero is zero. In particular, a vector with finitely many nonzero projections
is their sum. Applying this to an eigenvector identifies each subspace with
the entire eigenspace for its scalar.

For a finite-dimensional invariant subspace \(S\), write \(V\) for the restricted
operator. If a family scalar \(\lambda\) is outside the spectrum of \(V\),
then \(V-\lambda I\) is surjective on \(S\) and its image has zero projection
onto the scalar subspace for \(\lambda\). The finite spectrum leaves only
finitely many possibly nonzero projections of a vector in \(S\). Thus every
vector in \(S\) belongs to the algebraic sum of the family.
