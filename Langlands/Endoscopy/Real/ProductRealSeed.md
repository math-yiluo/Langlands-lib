# Realizing a regular elliptic parameter for the scalar test

`EllipticSeed` consists of a genuine character of the ρ-cover and a
regular differential, with the condition excluding a Weyl stabilizer of
negative imaginary signature. Work with `IsConnectedRealPoints`, an
elliptic Cartan, a positive system and a Haar measure on the norm-one group.

`EllipticSeed.realize` gives a discrete series modulo the split component
with trivial split character, whose regular character has a nonzero
coefficient at the given genuine character. This applies the regular case
`exists_ellipticCartanDiscreteSeries_of_regularDifferential` of
`EllipticCartanLocalRepresentations`. For the identity component of the
norm-one group the required existence theorem follows from
`fullSliceRegularParameterExistence_of_fundamentalSeries` using
`compactCartanFundamentalSeries` and `blattnerCartanTrace`. The regular
character input is `Archimedean.harishChandraRegularCharacter`.

Fix a homomorphism from the group of scalar tests to the central Cartan
subgroup, and a scalar character $a$ with $a^2=1$. `HasWeights` requires a
Cartan logarithm of each test point and `ScalarLog` coordinates at that
logarithm for the differential and the half sum. `EllipticSeed.action`
combines `DiscreteOccurrence.action` with `centralCharacter_scalar`. Every
discrete occurrence with trivial split character then acts on every vector
at $t$ by
$$
 a(t)^{\operatorname{scalarHalf}(x)} / a(t)^{\operatorname{rhoSum}(s)}.
$$

For the application to a prescribed packet, `EllipticSeed.centre` assumes
that its proposed central scalar at each test element is an eigenvalue in
every such occurrence. The realization theorem supplies one occurrence.
Compare the two scalars on a nonzero eigenvector and cancel the vector.
`Discrete.common_of_seeds` applies this argument to a family indexed by
discrete standard sums, then uses `Discrete.scalar_common` to compare the
corrected scales over two number fields. The parameter assignment, its
weight coordinates and the packet identification on vectors remain
hypotheses of this comparison.
