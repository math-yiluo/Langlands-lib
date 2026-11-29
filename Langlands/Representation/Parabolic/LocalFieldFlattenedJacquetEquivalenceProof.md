# Flattened and iterated normalized Jacquet equivalence

`Langlands.AllField.Parabolic.localFieldFlattenedJacquetEquivalence` proves
[`LocalFieldFlattenedJacquetEquivalenceStatement`](LocalFieldFlattenedJacquetEquivalenceStatement.md).
Its forward map is `flattenedJacquetQuotientMap`. This intertwiner uses the
actual normalized actions on the flattened and iterated quotients, with the
iterated action transported by `flattenedLeviEquiv`. The forward map sends
the flattened class of each vector to the iterated class of that vector.

For the inverse, start with the map from the original representation to its
flattened quotient. By `flattenedUnipotentComparison`, this class map is
invariant under the composed radical. The outer radical lies in the composed
radical by `radicalInPreimage`, so `Jacquet.lift` descends the class map through
the outer quotient.

On an outer class represented by a vector, the normalized outer action of
an element of the refined radical is induced by its block diagonal lift.
The outer half-modulus on that element is one by
`leviHalfModulus_refinedUnipotent`, and `preimageSection` puts the lift in the
composed radical. The map out of the outer quotient therefore identifies
the two terms of each refined coinvariant relation, so a second
`Jacquet.lift` gives the map from the iterated quotient to the flattened
quotient.

Both composites fix classes of the original vectors. Surjectivity of the
quotient maps gives the inverse identities everywhere, and the intertwining
identity of the forward map equips the linear equivalence with the required
representation equivariance. The subgroup and quotient arguments apply to
every block refinement, including empty blocks at rank zero.
