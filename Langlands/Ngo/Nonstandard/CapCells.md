# Cap operators on homogeneous cells

This calculation derives the diagonal part of the cap matrix used in the
specialization argument of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §7.4.7 and Proposition 7.7.4. It uses the shift convention of
`StalkRowCoordinates` and the support and ambient retracts of `capRowIn`
and `capRowOut`.

In row $j$, column $i$ is an ordinary stalk in degree $-j$ of the perverse
piece, hence in degree $i-j$ of the shifted object. `capCellIn` uses the
support inclusion, inverse `cellShift`, splitting inclusion and ambient
inclusion in that order. `capCellOut` uses the opposite projections and
the forward shift. `capRowIn_cell` and `capRowOut_cell` compute the row
maps on homogeneous inputs by applying the two coordinate identities and
functoriality of stalks.

`HasColumnValues.of_homogeneous` applies these identities to a map lowering
total degree by one. In the same row the output has column $i-1$, since
$(i-1)-j=(i-j)-1$. Thus it suffices to verify the single coefficient from
$i$ to $i-1$ for each inserted vector. `HasColumnValues.of_local` specializes
to a derived cap action. Given a comparison preserving tensors and a local
shifted unit map realizing the class, `derivedCap.local_of` and
`derivedCap.preservesPairing` furnish the homogeneous maps. Identification
of those coefficients with evaluations of the prescribed column morphisms
is an explicit hypothesis.
