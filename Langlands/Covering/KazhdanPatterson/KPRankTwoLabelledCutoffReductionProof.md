# Removing the cutoffs and recovering the signed local factors

`kpRankTwoOrbitalMatching_of_labelledCutoff` uses the labelled cutoff
comparison and the discrete-series metaplectic correspondence to establish
`KPRankTwoOrbitalMatchingStatement`.

For a matched pair, the covering test is trace class and remains so under
postcomposition by each word. Thus `kpIndicator_trace_tendsto` removes the
covering cutoff. On the ordinary side, the projected Haar ratios give a
single scalar $c$ with $U(g)=cT(g)$. Trace class of the discrete compression
persists under scaling and under each outside word by
`discrete_word_traceClass`. Hence `ordinaryCutoffTrace_tendsto` removes the
ordinary cutoff. The lemma `line_sub_of_cutoffs` uses `compare_of_cutoff`
to compare the constant terms, then subtracts the two `LineTrace` terms in
the opposite order to represent the covering trace minus the ordinary trace.

Now take a contributing outside-spherical ordinary summand. By
`kpOrdinaryComponentDetection` it has irreducible admissible local factors
and a tuple $f^0$ of trace one tests. The archimedean hypothesis applies at
$f^0$. Use the same detection theorem with $cL(a,s)$, which still commutes
with the local actions and satisfies the required trace class condition.
The positive real part of one matched weight forces a nonzero trace on
every local factor at that tuple of matched tests.

For each finite place use `kpRankTwoSignedLocalLift` with the completion,
the inverse Hilbert pairing convention and the kernel character of the
cover data. Choose the resulting genuine and ordinary representations and
signs simultaneously. Each sign has norm one and is valid on all matched
pairs at its place. These choices, the occurrences, the tuple $f^0$ and
the normalized archimedean factor give the required orbital comparison.

Finally `kpRankTwoLabelledCutoffReduction` uses
`kpRankTwoLocalResidual_of_speh` for the residual input. It applies
`kpRankTwoOrbitalMatchingReduction`, `kpRankTwoLabelMatchingReduction`,
then `kpRankTwoDiscreteMomentReduction` with `kpDiscreteFiniteComponent`.
The resulting discrete trace comparison remains conditional on all three
hypotheses of `KPRankTwoLabelledCutoffReductionStatement`.
