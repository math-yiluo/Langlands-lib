# Projection of a stable sum onto the last factor

`OrbitalProductFibre` describes an equivariant group decomposition in which
the given fibre corresponds to a product of two sets. The first set is
nonempty and all its elements are twisted conjugate to each other. This
condition is useful when leading general linear blocks have a unique class.

`OrbitalProductFibre.project` keeps the indexing of the representatives
and projects their values onto the last factor. Indeed, conjugacy in the
original group is equivalent to conjugacy in both factors, by splitting
and recombining the conjugating elements. Every point in the last fibre
can be paired with a member of the first set, proving coverage. If two
projections are conjugate then both coordinates are conjugate, proving
distinctness of the projected classes.

`OrbitalProductFibre.smul_sum_eq_project` applies
`OrbitalMeasuresAt.smul_integral_eq_slice` at each representative and sums.
It assumes that the centralizer normalizations differ from the product by
one common scalar and that each slice is the same function on the last
group. The leading orbital measures may depend on the representative.
The signs are all one, as in the regular stable matching identity.
