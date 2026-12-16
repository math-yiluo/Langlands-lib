# Field points of the lattice functor

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §3.1, p. 39,
describes the general linear affine Grassmannian using lattices. The
matrix description in §3.6, pp. 45–46, uses this identification on points.
`FieldLatticeStatement` expresses the compatibility of the two descriptions
for any field \(K\) and any rank \(n\).

For a \(K[[t]]\)-submodule of \(K((t))^n\), the finite projective,
full-span condition `Loop.IsLattice` is equivalent to the finite generation
and full span required by `Submodule.IsLattice`. The equivalence from
matrix cosets to `Loop.Lattice n K` sends the class of \(g\) to the
submodule \(g K[[t]]^n\). Thus the submodule used to test stability under
a matrix is the same one used in the functor of lattices.

This specialization uses the field hypothesis on the coefficient ring.
The functor on general test algebras retains projectivity over the disc.
