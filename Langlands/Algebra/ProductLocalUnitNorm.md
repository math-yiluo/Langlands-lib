# Unit Hilbert 90 over products of local rings

The map `productLocalResidueMap` takes the residues in each factor. It
is surjective and reflects units. Its kernel is the Jacobson radical.
Unit reflection proves one inclusion through the unit characterization
of the radical. For the other inclusion, each kernel of a projection
to a residue field is maximal.

For a finite product with finite residue fields,
`exists_isUnit_add_mul_map_of_productLocal` lifts the Artin element of
`FiniteUnitNorm.exists_isUnit_add_mul_map` through this quotient. Every
automorphism preserves the Jacobson radical, so the involution descends to
the finite quotient. A lift of the Artin element has the requisite unit
property by unit reflection.
