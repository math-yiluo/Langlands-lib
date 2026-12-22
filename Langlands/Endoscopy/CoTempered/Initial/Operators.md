# From multiplicities to the operator hypotheses

`InitialRules.inputs` constructs `InitialTableInputs` from the local comparisons in `StarInitialRows`. It uses equality of individual multiplicities to transport the derivatives under the Aubert permutation. At even multiplicity the top derivative criterion translates absence of the output into vanishing of the full power, so `EvenPreviousAt` provides the preceding derivative. On the inducing occurrence, `NegativeModels.expansion` applies after identifying the group, family of parabolics and representation. Positivity of the rank follows from the support of the inducing parameter.

The remaining fields use the specified zero-exponent and isolated-line data. `InitialOperators.isolated_of_line` also derives the latter from a unitary line, the isolated splitting, commutation of induction with the permutation and the rank-one alternating identity, using `InitialRankOne.of_unitaryLine`.
