# Finite-chart comparison at the Fourier origin

Let \(k\) be a finite field, let \(\ell\) be a prime different from its
characteristic, and let \(\psi\) be an additive character. For a bounded
constructible complex \(K\) on the source line, `originFourierTraitStalkIso`
identifies two coefficient modules. The source is degree \(-1\) of the
vanishing stalk of the transform restricted to the origin trait. The target
is degree \(-1\) of the vanishing stalk at infinity of the shifted extended
kernel on the finite chart. The isomorphism is natural in \(K\) and
intertwines the arithmetic Galois actions.

The maps and actions in `chartConeMaps` are transported from the functorial
specialization cones. The third components of `chosenChartPushforwardExchange`
therefore satisfy `IsNaturalVanishingCyclesProperExchange` for these systems.
The first two components, naturality, and equivariance are the corresponding
properties of the chosen exchange on cones.

For the finite chart, `isFiniteFourierStalkComparison_of_exchange` combines
this exchange with the trait restriction isomorphism and acyclicity on the
affine source open. Taking degree \(-1\) gives
`finiteFourierOriginRestrictionIso`. The comparison of the two presentations
of the origin trait uses `finiteFourierTargetTrait_origin`. Transport along
this equality preserves the action by equality induction. The composite
isomorphism has the naturality and equivariance of these two identifications.

This is the finite-chart comparison of Laumon (1987), §2.3.2.1, with the
proper exchange of SGA 7 XIII (2.1.7.1).
