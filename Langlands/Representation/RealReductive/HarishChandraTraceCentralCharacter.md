# The infinitesimal character in the trace distribution

`expChartCentralCharacter` transports a central character along the
equivalence of enveloping centers induced by the exponential-chart
Lie algebra equivalence.

On an inner-type real reductive group, a central enveloping element
commutes with adjoint transport. For an irreducible unitary
representation, `SmoothVectorManifold.exists_smul_of_adjointInvariant`
gives its scalar action on the smooth vectors. Inclusion of the
Harish-Chandra vectors respects the enveloping actions in the two
coordinates. The density of the Harish-Chandra space supplies a
nonzero vector, and evaluation at that vector identifies the scalar
with the transported central character.

Integration of a smooth compact test produces smooth vectors.
`smoothIntegratedManifoldTestAction_enveloping_apply` identifies left
enveloping differentiation on the test with the enveloping action on
these outputs. The integrated operator is thus multiplied by the
prescribed scalar, and trace linearity gives
`hasDistributionCentralCharacter_of_trace`.

The proof uses the scalar action and integrated differentiation in
`HarishChandraIntegratedEnvelopingAction`, together with the comparison
of enveloping actions in `HarishChandraManifoldEnvelopingAction`.
