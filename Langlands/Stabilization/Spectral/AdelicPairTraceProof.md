# Proof of the endoscopic trace evaluation

The proof of `adelicPairTrace` has two steps, corresponding to spherical
transfer and the summation in Mœglin–Waldspurger II, X.5.6–X.5.9.

Fix one source pair mapping to \((\nu,c^V)\). On all the nonzero rows
for this pair the target spherical character is \(c^V\), by the label
bound and uniqueness of spherical transfer. The projected source
coefficients likewise have character \(c'^{V}\). On either side every
base test in a spherical presentation has a bound on its displayed
compact types. Finite incidence on the target, and semi-finiteness at
the fixed pair on the source, give finite support on that test.
`HeckeSum.evaluate` therefore takes the finite sum over insertions
outside the series of character values, extracting the corresponding
Hecke eigenvalues. These eigenvalues agree term by term. The ordinary
comparison on the matched base tests proves
`DiscreteSource.SphericalMatch.comparison`. An ordinary match needs
only the input comparison.

For the sum over source pairs, realize the ordinary character at the
given test as a `LeviCharacter` with one term, a one-point measure of
mass one and weight one. Its type bound follows from the test itself.
Apply `adelicLeviComparison` with the transferred family coefficients
and the preceding comparison for each source pair. This both proves
finite support of the restricted source traces and computes the sum
as evaluation of `B.atPair`. By `adelicDiscreteDecomposition` the latter
is a projection of the full family coefficients, so `trace_part` gives
exactly the asserted trace. The same decomposition gives ordinary
matches for unit tests, which can be chosen simultaneously on `B.E V`.
