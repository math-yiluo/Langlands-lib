# Local comparison in orbit coordinates

`OrbitCoordinates.LocalComparison` records topologies on the scalar tensor algebras and the continuity and integrality properties needed for the coefficient identifications. It requires that a scalar unit lift to an integral unit if all of its scalar images and their inverses are integral.

The assembled homomorphism is continuous by projection to the points of each restriction of scalars and continuity of each tensor matrix entry. Applying this also after inversion gives continuity into the matrix units. The closed embedding that forgets the multiplier then gives continuity in the similitude group.

For the level comparison, an integral matrix has integral scalar multiplier in every coefficient field by the adjoint identity. Apply this to a level element and its inverse to obtain the lift of the multiplier unit. Conversely the entry and unit lifts extend each restricted point over the ring of integers by `IntegralBlockOrbit.extends_entries`. Inverting the resulting integral section shows that the inverse matrix is integral as well.

Finally `comparison` identifies the product points with an embedded group having the same image, using the two injective homomorphisms into the ambient group. If the level, torus, Borel and radical are given by intersection, the topology and level arguments above and the three triangular comparisons from `OrbitPointAssembly` supply `IntegralBlockProduct.Comparison`.
