# Limit data on a connected group

`isLimitOfDiscreteSeries_of_equivalent` transports the limit data across a continuous
complex-linear intertwining equivalence. The intertwiner carries finite orbit spans to finite
orbit spans. It carries each Lie difference quotient to the corresponding quotient in the
target representation, so it commutes with the iterated derivatives of smooth vectors.
The inverse has the same properties. The resulting equivalence of Harish-Chandra spaces
intertwines the compact and Lie actions. Precomposing the tensoring map with the inverse of
this equivalence preserves its injectivity and range in the tensor product.

`exists_limitOfDiscreteSeries_of_connected` applies this result to a nondegenerate limit
of a connected group. The direct sum of the subspaces in `IsNondegenerateLimit` spans a
nonzero representation, so it has a nonzero summand. As the identity component is the
whole group, that closed summand is invariant under the full action and irreducibility
makes it the whole representation space. Its inclusion is a continuous intertwining
equivalence with the restriction to the identity component. Transport along the inclusion
supplies the desired compact Cartan, form and positive system.
