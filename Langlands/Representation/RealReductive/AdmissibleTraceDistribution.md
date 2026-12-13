# Trace distributions and smooth germs for admissible representations

`HasGlobalCharacter.manifoldTrace` regards an ordinary global character as
a complex linear functional on manifold tests in exponential coordinates.
It evaluates to the trace of the integrated action. On tests supported in
a compact part of a chart, continuity in `HasGlobalCharacter` bounds the
functional by a finite supremum of seminorms. Restricting the test to the
chart and using `ManifoldTestFunction.seminorm_toChartTest_le` bounds this
supremum by the sum of the coordinate derivative bounds through the largest
index involved. This proves the distribution condition.

For conjugation invariance, the conjugation map preserves Haar measure.
The integrated action of the conjugate test is conjugate to the original
operator, so cyclicity of the trace gives the required equality. On a full
slice with trivial Lie split component, assume inner type, admissibility
and a specified infinitesimal character on the Harish-Chandra module.
`integratedOperator_fullSliceEnvelopingTest_eq_smul` gives the scalar
equation on integrated operators. The full slice test equivalence and the
exponential chart enveloping equivalence transfer this to the manifold
trace with the transported central character.

`RealReductiveGroup.exists_localRegularTraceDensity_with_centralGerms`
uses the compact multiplicity bound and `globalCharacter` to produce the
global character for the pushforward of slice Haar measure. Applying
`IsConjugationInvariantDistribution.exists_regularEigenfunctionGerms`
to the preceding equations gives a smooth representative on the
Harish-Chandra regular set. Restrict to the real reductive regular set
and pull the integrals back to the full slice. This gives a local trace
density with the specified eigenfunction germs for any split character.
Unitarity and irreducibility are unnecessary here. The conclusion concerns
tests supported in the regular set and makes no assertion about local
integrability across its boundary.
