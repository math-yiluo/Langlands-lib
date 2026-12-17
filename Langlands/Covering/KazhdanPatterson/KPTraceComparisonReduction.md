# Reduction of the spectral identity to local transfer results

`KPTraceTransferInputs` is the conjunction of `KPSphericalOrbitalTransferStatement` and `KPTraceArchPowersStatement`. The first concerns the transfer of finite spherical functions. The second supplies test families at infinity with matched central averages, nonvanishing on the prescribed source, and a convolution power relation on both sides. These are the inputs used by `MatchedPowers.comparison` once measures and central characters have been chosen.

`KPTraceTransferInputs.comparison` proves `KPTraceComparisonStatement` conditional on that conjunction. The conclusion includes the common nonzero scalar, the genuine discrete representations and their outside lifts, the local models, summability and the identity for all the specified tests.

The proof first works with fixed cover data and a fixed linear index in `KPTraceCoverData.comparison_of_transfer`.

1. `exists_sourceCharacters` uses sphericity and the local torsion conditions to choose compatible global characters. Triviality on the split centre makes the linear character trivial on the positive idèles used in the splitting.
2. Use the topology of `tensorTopology` and the Borel structures on the two groups modulo the split centre. Their centres are closed and locally compact. Normalize the covering Haar measure by `exists_projectionMeasure` with the linear measure of `kpTraceLinearUnitary.haar`.
3. Choose Haar measures on the positive factor and the two centres. `exists_placeTensor` supplies the local central measures, nonzero constants and a tensor realization with the required `PlaceCharacters`.
4. Apply the archimedean hypothesis with these local measures and characters, then invoke `MatchedPowers.comparison` with the spherical transfer hypothesis, the chosen data and the original invariant quotient measure. The prescribed measures at the selected finite places are retained throughout.

Finally the parameters of `KPTraceComparisonStatement` give a `KPTraceCoverData` and a `KPLinearIndex` directly. The finite local hypotheses give `TraceComponents` and the root-of-unity conditions separately. With these identifications the conclusion of the fixed-data result is the required existential trace identity.
