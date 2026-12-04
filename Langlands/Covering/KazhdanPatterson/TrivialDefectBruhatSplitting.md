# Splitting a special-linear cover with trivial coroot defects

`exists_splitSLOfTrivialDefects` states that a central cover of
`SL_{r+1}(F)`, with `r` positive and coefficients killed by an exponent `n`
nonzero in `F`, has a homomorphic section when every power coroot defect is
trivial. In rank at least two the section is `splitBruhatOfTrivialDefects`;
in rank one it is the section `rankOneCoordinateLift` from the rank-one
presentation.

Use the canonical upper-unipotent lifts, the split diagonal subgroup of
`TrivialDefectTorus` and the Weyl lifts along reduced expressions. They give a
normalized Bruhat section. The braid relations and the simple squares express
a Weyl lift times a simple Weyl lift as a diagonal lift times the Weyl lift of
their product.

The image of the section is stable under right multiplication by upper
unipotent lifts and by diagonal lifts. To multiply by a simple Weyl lift,
extract the adjacent coordinate of the right unipotent factor
(`slUpperUnipotent_adjacent_factor`) and move the remaining factor through the
simple Weyl lift. If the preceding Weyl permutation sends the adjacent root to
an upper root, move that root through its lift. If it sends the adjacent root
to a lower root and the parameter is nonzero, first use the rank-one identity
`transvectionPowerLift_mul_rootWeyl_negOne` to exchange the root for its
opposite. The zero parameter leaves just the product of the Weyl lifts. These
products again have lifted Bruhat factors.

The elements preserving the image by right multiplication form a submonoid.
It contains each section value by its Bruhat factorization. The product of two
section values is therefore another section value, and projection identifies
its argument with the product downstairs (`projection_splitBruhatOfTrivialDefects`).
