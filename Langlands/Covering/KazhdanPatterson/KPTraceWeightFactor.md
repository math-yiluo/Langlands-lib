# Character weights for the trace test on the KP cover

`KPTraceCoverData.TraceWeightFactor` expresses the covering coefficient prescription from `KPWordTraceComparisonStatement` for a single summand $X$, using the concrete operator `traceTest`. For every real labelling $d$ and label $t$, every choice of finite Haar measures, tests and admissible irreducible local models occurring isotypically at the selected places, the discrete weight is

$$
\mathbf{1}_{d(X)=t}\left(\prod_{v\in V}\Theta_{\delta_v}(f_v)\right) z(g).
$$

`exists_traceWeightFactor` realizes $z$ as the trace of the integrated operator for an irreducible unitary representation of the infinite adelic linear group. This holds for a genuine summand in the given orthogonal family of irreducibles, assuming the outside fixed-line and level conditions in `OutsideLine` at all unselected finite places. The rank is greater than one and Mezo's first assumption is imposed. No trace-class estimate on the whole discrete spectrum is needed for this individual weight.

The proof uses `kpGenuineArchimedeanFactor` to choose a pure archimedean constituent with uniform finite level. `summand_infiniteFactor` supplies the irreducible action along the infinite splitting and the trace-class integrated operators. The two embedding identities `traceFiniteMap_inclusion` and `traceLocalEquiv_embedding` transport the given local models to the actions required by the compression and product formulas. The local equivalences are continuous by `traceLocalHomeomorph`. Applying `kpSummandProductTrace` gives the product identity on the summand. Finally `kpLabelTestOperator_distribution` with `kpFiniteTestRestriction` computes the extended test's discrete weight.
