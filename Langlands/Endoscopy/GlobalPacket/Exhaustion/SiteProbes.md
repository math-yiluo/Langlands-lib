# Excluding one simple site by finite tests

`SiteProbesStatement` is a sufficient criterion for an empty discrete fibre at
one simple site and one linear parameter. It is a derived step toward the
exhaustion in Arthur, *The Endoscopic Classification of Representations*,
§1.5, Theorem 1.5.2, pp. 45–46, and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, Theorem 2.5.2, pp. 34–35.
The finite test criterion comes from the positive character expansion and
level corrections in the Library.

Fix a spectral expansion, comparison, parameter and simple site. `SiteProbes`
asks for models at the parameter's radius and class. Each selected index at
that site must belong to some finite triangular orbit block of the full
expansion. For each probe of that block the tests must admit matching lifts
to the original test space. At all sufficiently large levels the weighted
sum of the original coefficient traces on these lifts must equal the
weighted sum of the corresponding `LevelCorrections.Value` values, for
every choice of those values. The level threshold can depend on the probe.
No vanishing test is required for unrelated blocks.

Given `LevelCorrectionsStatement`, the comparison at parameters, the family
frames and these probes, the selected set is empty, the trace form is zero
and the closed subspace inside the discrete space is bottom. Other sites at
the same parameter can still contribute. Construction of the models and
probes and verification of the weighted equalities are hypotheses.
