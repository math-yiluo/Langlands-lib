# Testing a split central cocharacter on its support

`ClassicalSupportedCenterStatement` is a refinement of the signed block criterion for one fixed cocharacter. It is used in the p-adic comparison of central scalars for AGIKMS v3, Appendix A.6, Lemma A.6.1 and §1.7. The archimedean treatment is separate.

Let a matrix frame realize the Levi, fix a field unit and a representation, and prescribe torus values by a lattice homomorphism. For each nonzero coordinate of the chosen split central cocharacter, suppose the signed block has a representative with the required torus matrix and prescribed scalar action. The conclusion gives that scalar action for the chosen cocharacter evaluated at the same unit.

The underlying calculation is integral. Eliminating an index by subtracting its coordinate times the signed block also eliminates every coordinate with equal or opposite restriction and leaves all zero coordinates zero. Thus the calculation only needs blocks in the original support. This matters for the full even orthogonal group when a split final plane is present and the cocharacter vanishes on its axis.
