# Smoothness over generic parameters in a split chart

`Langlands.Ngo.Hitchin.Wall.smooth_split` applies the incidence method to
the split Weyl quotient. This is the local generic smoothness step for
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.7, Proposition
4.7.1 and Lemma 4.7.3. It assumes the fixed-point evaluation properties and
jet interpolation in the chart. The parameter scheme is locally Noetherian
and smooth, and the chart is smooth of relative dimension one over the
algebraically closed field.

Both split spaces are smooth by their polynomial presentations. This also
gives local finite presentation of the quotient map. The split quotient is
finite by `toralCoverFinite`. `smooth_at_variable_point` gives smoothness of
evaluation, so the projection from the incidence to the toral space is open.

Outside all root hyperplanes the product of the roots avoids the prime
ideal of the point. Thus the quotient value lies in `toralRegular`.
`toralRegularTorsorGraph` gives étaleness there. Restriction and base change
give étaleness of the incidence over the product on this open, and projection
from the product to the parameter scheme is smooth. The smooth locus pulls
back along open immersions, giving smoothness in the full incidence.

Each root is prime by `toralRootPrime`, and its complement is dense since the
toral algebra is a domain. `wall_supplement` and `hits_wall` give density of
smooth points above each wall. `smoothAtGeneric_of_wallDensity` combines
these facts with finiteness over the relative curve. A nonsmooth point over
a generic parameter would force a chain of two strict specializations in a
fiber of dimension at most one. The argument also covers an empty root set,
when every point lies over the regular open.
