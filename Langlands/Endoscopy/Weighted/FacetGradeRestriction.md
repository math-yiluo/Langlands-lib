# Restriction on finite grades and on tests

The common grade in `FacetReduction` is a fixed subgroup of the toral and
root coordinates. The subsystem condition in `FacetRestriction` keeps the
torus and the indicated root lines. This module derives the maps between
the two grades directly from these definitions. It applies to any such
restriction of the transport, without a choice of a local field or a
rational lift for a residue vector.

For each tame operator, the omitted roots remain outside the subsystem.
Indeed, a preimage of a retained root can be obtained by applying the
inverse permutation of the subsystem, and the ambient permutation is
injective. Consequently `Transport.Restricts.includeGrade`, which preserves
the toral entry and inserts zero on omitted roots, respects the descent
conditions. The root conditions on the retained entries follow from
equality of their depths and the index and residue comparisons. On omitted
entries both sides of the descent equation vanish.

`projectGrade` forgets the other coordinates. The same transport equations
verify that this preserves the grade. Both maps are additive and the
projection is a left inverse to inclusion. The range consists exactly of
the vectors vanishing on all omitted roots, since such a vector is
reconstructed by including its projection. The restriction conditions
compose, and two successive inclusions give the direct inclusion by
`insertRoots_trans`. No equivariance for a compact subgroup is asserted
for the projection.

For compatible rational coordinates, `Chart.Coordinates.Restricts.reduce_map`
is the leading-term identity with codomains restricted to the grades.
`pullback_test` applies an arbitrary complex function to this identity
on the smaller lattice. Outside it the ambient lattice membership test
also fails, so both extensions by zero vanish. The function on the
smaller grade is precomposition with the common inclusion, independent
of the field used for the Lie algebra.
