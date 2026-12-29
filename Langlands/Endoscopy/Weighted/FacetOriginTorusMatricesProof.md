# Specializing one diagonal matrix to the two origin tori

`Facet.originTorusMatrices` proves `OriginTorusMatricesStatement`.
For each character $\chi$, the identities for $f$ show that $f(\chi)$
is a unit of the integral ring with inverse $f(-\chi)$. These units give
an additive map from the character lattice to the additive version of the
unit group. Evaluate it on each weight of the common representation to
form an invertible diagonal matrix over the integral ring.

For either chart, transport the map on characters through the inverse of the
chart's weight identification and apply the ring map on units. The split
torus character evaluation theorem `exists_torus_characterValue_eq` from
`FacetProjectionProof` realizes this map by a point. Applying it first to
the inclusion and then to residue reduction gives both prescribed character
identities, by cancellation of the weight equivalences with their inverses.

Finally, `modelMatrix_torus` expresses each point matrix as a diagonal of
character values. Ring maps preserve diagonals. On the generic side the
weights agree by definition, and on the residue side `T.common.wt_eq`
identifies the weights transported back to the common lattice. This proves
both matrix equalities entry by entry on the diagonal.
