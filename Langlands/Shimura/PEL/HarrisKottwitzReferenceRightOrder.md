# Right order of the Harris reference lattice

Let the level of an unramified chart agree with the given hyperspecial
stabilizer of the reference lattice. Then `referenceRightOrder_eq` identifies
the ring of all right multipliers preserving the lattice with the order of
integral matrices in that chart. Restricting the chart gives the algebra
isomorphism `referenceRightCoordinates` over the p-adic integers.

This is a lattice calculation derived from the two actions in the Harris
prime-local datum. For a central element, the chart of the completed left
order gives the same coordinates as the level chart. Its integrality therefore
implies preservation on the left and, by centrality, on the right. For an
integral unitary element with integral inverse, transport to a local group
point gives membership in the level, so the stabilizer condition gives
preservation on the right. `chartOrder_le_of_unitary` combines these two
cases to give containment of the chart order. The right order is finite
over the p-adic integers because the lattice spans. Maximality of the
integral matrix order in chart coordinates proves the reverse containment.
