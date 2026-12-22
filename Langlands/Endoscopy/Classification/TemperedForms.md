# Positive forms on tempered irreducible representations

`Langlands.Endoscopy.Classification.TemperedFormsStatement` gives the analytic implication needed on the tempered part of a local packet. Let $G$ be a locally compact Hausdorff totally disconnected group and let $\mu$ be a left Haar measure for the Borel structure on $G/Z(G)$. If a complex representation $\rho$ is irreducible and satisfies `IsTemperedModCenter ρ μ`, it admits a positive definite invariant Hermitian form. Here temperedness includes smooth admissibility and a unitary central character. For each smooth functional $\ell$, vector $x$ and $\epsilon>0$, it requires the descended function
$$gZ(G)\longmapsto |\ell(\rho(g)x)|$$
to belong to $L^{2+\epsilon}(\mu)$.

The second assertion applies this implication to every `LocalGroup` and every label `c` in its `Irr` type. It uses the predicate `LocalGroup.Tempered` with the center of the full group. It makes no assertion about which packet members satisfy that predicate. In particular the implication does not require a connected group or unimodularity.

This is a derived application of the limiting norm construction in `Langlands.Analysis.LpLimitNorm` to the smooth dual, using the left Haar approach of `Langlands.HarmonicAnalysis.HarishChandraSchwartz.LeftHaarQuotientUnitarity`. Irreducibility and admissible duality provide uniform norm comparisons on that dual and allow the positive form to be transferred back to the original model.
