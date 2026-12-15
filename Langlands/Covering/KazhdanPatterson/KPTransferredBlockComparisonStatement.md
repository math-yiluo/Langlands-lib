# Comparing block traces with separate archimedean tests

`KPTransferredBlockComparisonStatement` is an internal sufficient condition for the simultaneous KP invariant expansion. It allows different smooth compact kernels at infinity on the two sides and uses an induction hypothesis in the form of `KPBlockTraceInduction` for the lower rank contributions. This module proves the reduction. The analytic comparison is an open hypothesis here.

For the field, cover, completion identifications and nonzero finite invariant quotient measure of the invariant expansion, take a sufficiently large finite set of places, tame uniformizer data outside, compatible splittings and Haar measures inside, and an orthogonal decomposition of the discrete subspace into irreducibles. The condition asks for real labels $d$ on linear indices, central labels $δ$ on covering summands, and a trace function $χ_i$ for every member of the designated spherical cuspidal family. `KPRealizedArchTrace` means that the function is the trace of integrated smooth compact kernels for an irreducible unitary representation at infinity with the specified left Haar measure.

For each label, anti-genuine finite test with its orbital matches and Haar scales, and covering test $g$ at infinity, the condition asks for a linear kernel $g'$ and a family of lower rank systems satisfying the induction criterion. On each designated index at the chosen label, the linear trace at $g'$ must equal $χ_i(g)$. The scaled linear restricted word trace at $g'$ minus the covering trace at $g$ must have a block expansion over that family. The same kernel and expansion work for all words.

## Deduction

`kpWordTraceComparison_of_transferredBlocks` enlarges the initial set to admit the needed tame data. Choose realizations of the $χ_i$ together with the covering factors from `exists_traceWeightFamily`. Central labels imply simultaneous smoothing, so `traceTest_spectrum` gives the covering sums. `kpLinearOrbitalWeight` provides matching finite tests with the correct scales. Rank induction in `KPBlockWordExpansion.proper` yields proper isobaric support for the correction, and `CoverWordSpectrum.compare_orbital` gives the three weight series. The selected trace equality gives the linear weight prescription at the label. Off the label the weight vanishes. The covering prescription follows from the chosen covering factors.

`kpInvariantSpectralExpansion_of_transferredBlocks` concludes by applying the Hecke word separation and reconstruction theorem to this comparison.
