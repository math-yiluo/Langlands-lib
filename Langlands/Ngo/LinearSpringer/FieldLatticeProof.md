# Matrix cosets and field points of the lattice functor

`fieldLattice` proves `FieldLatticeStatement`, connecting the two lattice
descriptions in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §3.1, p. 39 and §3.6, pp. 45–46.
The coset calculation works for any field $K$ and any rank $n$. The
additional conditions on the spectral algebra in §3.6.1 concern the
Springer fibre inside this Grassmannian.

First `disc_isLattice_iff` translates module finiteness into finite
generation of the submodule. The spanning conditions agree. In the reverse
direction `Submodule.IsLattice.free` gives freeness over the principal
ideal domain \(K[[t]]\), hence projectivity.

The three parts of `grassmannianLattice` now apply. The image of the
standard lattice under each invertible matrix satisfies the lattice
condition. Two such images are equal exactly when the matrices have the
same coset, which both defines the map on the quotient and proves it
injective. Every lattice occurs as one of these images, giving surjectivity.
The resulting equivalence has underlying submodule `latticeOf g` on the
class of \(g\) by construction.
