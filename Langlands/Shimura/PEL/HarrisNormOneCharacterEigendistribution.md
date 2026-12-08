# The trace eigendistribution of a Harris norm-one character

`harrisNormOneCharacterEigendistribution` proves
`HarrisNormOneCharacterEigendistributionStatement`. Let `P` be a tempered Harris real
representation, let its centre act by `χ⁻¹`, and let `Θ` be a regular character function
relative to `χ` and the chosen Haar measure on the norm-one group. The restriction
of `P` gives a tempered irreducible unitary Hilbert representation `π` of the
norm-one group, taken with a maximal compact subgroup. Its trace defines an
invariant eigendistribution `T`. For every compactly supported smooth norm-one test
`f`, the integrated operator is trace class, `f · Θ` is integrable, and `T f` is both
the operator trace and the integral of `f · Θ`.

The proof takes a maximal compact subgroup containing the norm-one factor of the
Harris stabilizer. Every vector finite under this maximal compact is finite under
the Harris stabilizer. Each stabilizer element acts by a scalar from the central
character times the action of its norm-one projection, so its orbit lies in the
finite-dimensional span of the maximal compact orbit. The Harris \(L^p\) condition
for \(p>2\) now applies to the compact-finite matrix coefficients of `π`.

Continuity of the central character and the decomposition into a positive scalar
and a norm-one element extend each test `f` to a Harris test by
`TestFunction.ofNormOne`. The action formula for the Harris trace witness
identifies that witness with the integrated operator of `π`. The trace formula
therefore transfers to all norm-one tests. Since the norm-one group is of the
Harish-Chandra class, `isHarishChandraInvariantEigendistribution_characterTraceLinear`
gives the invariant eigendistribution property. This is a direct application of
the trace eigendistribution construction in
`Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution`.
