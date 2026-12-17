# Covering units and fixed lines outside a finite block

These are consequences of the tensor normalizations and corrected local coordinates used to compress a covering operator to one discrete summand in the comparison of Flicker and Kazhdan (1986, §20).

`CoverUnitsNormalized p T` means that at each finite place outside the finite set $T$ the scaled unit for the central measures $p$ equals `kpTraceTailUnit`. Given `TensorAverages` and Haar measures, `TensorAverages.exists_normalizedBlock` enlarges any prescribed $T₀$ to such a $T$. The proof restricts the cofinite unramified condition to the finite places and adjoins its finite exceptional set. The choice is independent of the discrete summand and the selected tests.

For `CorrectedPlaces`, the correction character is trivial outside $T₀$. There `tameLine` identifies the corrected embedding with the ordinary tame embedding. The nonzero fixed vector in `traceIndex` gives nontrivial fixed vectors in the isotypic local model by `IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot`. The tame model's dimension property gives the fixed line. For any block containing the finite places in $T$, `outsideLine` transports this to the adelic lifted level at all places outside the block and the archimedean places.

Under the same block containment and normalization, `Units.outside` identifies the corrected tests there with `kpTraceTailUnit`. A nonzero value forces the linear projection to be in the tame level, and the value on the lifted level is one. These two conclusions and the fixed lines are the outside conditions for summand compression.
