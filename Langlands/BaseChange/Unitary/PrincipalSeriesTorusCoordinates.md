# Valuation coordinates and the Weyl action for matrix tori

`MatrixChart.torusCoordinates` constructs the unramified torus coordinates for a
similitude matrix chart. This gives the diagonal-order model of the torus modulo
its hyperspecial level used to parametrize the unramified characters in
Casselman's spherical intertwining formula (Compositio Mathematica 40 (1980),
§§2–3). A matrix chart identifies the torus of the full group or of a standard
Levi with the diagonal similitudes.

The diagonal orders form a homomorphism from the commutative torus. Its image is
a submodule of the finite free abelian group of integer arrays indexed by matrix
components and diagonal positions. Each order vanishes precisely on the
corresponding diagonal unit, so the common kernel is the torus level. The
finite free basis of the image gives the valuation into `Fin rank → ℤ`.
Projectivity splits the surjection onto the image and gives the homomorphic
section used to evaluate a lattice element at the uniformizer.

`MatrixChart.latticeAction` works for any choice of `TorusCoordinates`. A
monomial representative of a Weyl element permutes the diagonal entries under
conjugation. As a result conjugation preserves equality of diagonal orders and
induces an action on the valuation lattice. The action moves the lattice orders
along the Weyl permutation and intertwines the valuation with conjugation.
