# The CM charts and their reference measure

For the unitary specialization of Clozel (1990), §6.1, pp. 282–285,
`cmRelative` selects the local quadratic data explicitly. `cmMatrix`
regroups linear coordinates over the places of the totally real field.
`cmOrdinary` and `cmLinear` identify the two given groups with the
multiplier-one subgroups of the products of these data. The ordinary
matrix coordinate is the regrouped chart matrix. The first of the two
upper coordinates is the regrouped linear matrix. These descriptions and
the local quadratic formulas give the level, twist, regularity and fibre
comparisons.

`cmTransport` uses the Haar measure at the regular base point associated
to the given tangent volume. For ordinary conjugators we regroup their
matrices into a single conjugator and invoke the transport theorem for
associated measures. For a tuple of upper conjugators the first projection
gives conjugators to the quadratic twisted norms. Regrouping these again
gives the conjugator required by the associated measure theorem.

To check the resulting map on **both** upper coordinates, apply the
relative twisted centralizer isomorphism to a point of the ordinary
centralizer. The image still has multiplier one. Its first projection
agrees with the given transport by the diagonal formula for scalar
extension. Injectivity of `linearEquiv` on the kernel now identifies the
points, which gives the full upper matrix identity.
