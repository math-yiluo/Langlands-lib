# The invariant eigendistribution of an irreducible connected limit

`IsLimitOfDiscreteSeries.manifoldTrace` transports the linear trace of `ConnectedLimitTrace` along the equivalence from manifold tests to full slice tests, with trivial split character. A compact Cartan ensures that the zero group is the full group and the split Lie component is zero.

## Proof

Push the given Haar measure forward to the ambient group. Change of variables identifies the two integrated operators, so their traces agree. The multiplicity bound for the limit and its admissibility give `HasGlobalCharacter`. The global trace is an invariant manifold distribution by `GlobalCharacterDistribution`.

For the eigenvalue equations, take a central element in the enveloping algebra of the complexified tangent Lie algebra. Transport it back to the enveloping algebra of the linear realization. The identity `chartEnvelopingHom_eq_expChartEnvelopingEquiv` identifies its left action on a manifold test with the full slice differentiated test. The result `integratedOperator_fullSliceEnvelopingTest_eq_smul` from `TensoringTrace` gives the scalar action on integrated operators from the scalar action on Harish-Chandra vectors, by approximation with compact finite types. Trace class and linearity give the same scalar on traces. Finally, irreducibility and admissibility provide the required infinitesimal character in inner type.

For the character distribution see A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), §X.1, printed pp. 333–334. For the scalar character actions see A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed. (2000), 0.2.5 and 0.2.7, printed p. 4. The proof uses no unitarity hypothesis on the limit and does not assert local integrability across the singular set.
