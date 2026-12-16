# Passing the uniform relative result to unitary charts

The theorem `unitaryRegularSphericalFundamentalLemmaOfUniform` proves the
[chart implication](UnitaryRegularSphericalFundamentalLemmaOfUniform.md).
Supply the uniform hypothesis directly as the first argument of
[`unitaryRegularFundamentalLemmaOfCore`](UnitaryRegularFundamentalLemmaOfCoreProof.md).
For its second argument, specialize
[`unramifiedSimilitudeRegularUnitFundamentalLemma`](../../BaseChange/Unitary/SimilitudeRegularUnitFundamentalLemmaProof.md)
to each local field and positive rank, with all seven universe levels zero.

The first conjunct of the resulting pair gives regular stable matching for
`B.hom φ` and `φ` for every spherical base change `B` and every spherical
test `φ` in the [unitary statement](UnitaryRegularFundamentalLemma.md).
