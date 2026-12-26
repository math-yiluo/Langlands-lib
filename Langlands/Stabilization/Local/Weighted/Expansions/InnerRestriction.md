# From restriction for inner twists to comparison for all systems

`InnerRestrictionStatement` combines the reductions in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.2.7–9,
printed pp. 338–343, with III.7.5, printed p. 405. It uses compatible
transfer diagrams as in III.2.5, printed pp. 332–335. It is an implication
for two families of `ComparisonInputsB` with a common untwisted model.

## Comparison data

`InnerRestriction` includes the model with identity twists on the ambient
group and the Levi. Triviality of the model cocycle follows from its inner
triplet hypothesis. The data specify a model system for each source system,
a product chart for lifting compact tests, and `StableRegularRestriction`
for each system. This last condition entails the ordinary orbit, proper
Levi and smaller stable recursion diagrams of III.2.7–8. `RegularFibres`
provides the common support parameters for the Levi transfers.

`InnerParameters` matches a source Levi datum with a model Levi datum. It
requires commutation of restriction with transfer on tests for both the
Levi and the ambient parameters, together with a transpose on supported
stable inputs and the matched center quotient kernels of III.2.9(2).

In the sum of III.2.9(1), the terms act on auxiliary stable test spaces.
`AuxiliaryRow` supplies coordinates for such a term using a stable recursion
on invariant quotients. Its value formula is required only where the
corresponding input is stable and has ambient strongly regular support.
`AuxiliarySquare` requires this support for the chosen source fibres and
compatibility of the input and test coordinates with the restrictions.
It includes the ordinary and smaller-group diagrams for applying III.2.8(i)
to these two recursions. These coordinate choices and the geometric
identifications are hypotheses. All rows use the supplied transfer factors,
neutral-centralizer measures and Haar coordinates.

## Consequences

For each system the conclusion descends measured regular stability from
the model. It identifies the endoscopic integral on restricted tests with
the model integral at the transposed Levi input. The regular comparison
hypothesis on the model then yields `HasRegularModel` and measured
comparison on the original regular subspace.

The final implication assumes regular comparison for all the model systems
and takes the simultaneous induction hypotheses, equisingular expansions
and spanning by nonexceptional developments of `FamilyComparison`. It
concludes comparison on each stable fibre and [II] 1.16(ii) on the whole
geometric subspace for every system in the supplied family. Existence of
the comparison data and the model theorems of III.1.1 remain separate
requirements.
