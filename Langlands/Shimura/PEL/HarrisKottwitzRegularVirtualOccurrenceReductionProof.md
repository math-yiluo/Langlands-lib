# Reduction of regular virtual occurrence

`harrisKottwitzRegularVirtualOccurrenceReduction` proves the implication in
`HarrisKottwitzRegularVirtualOccurrenceReductionStatement`. The two premises
supply rational existence and correction for the same rational entry.

From `VirtualAdmissible`, take the positive period, ellipticity, regularity
and multiplier. Use the given twisted element and its lattice for the
existential test in `VirtualReferenceConditions`. Its matching norm equality
is unchanged when replacing the away entry by one. This produces a
reference `Z` at the original period through the first premise.

Apply the second premise to `Z`. Choose the unobstructed family of local
differences, apply localization to it, and apply realization to this family
and the resulting global lift. The resulting polarized object has both
required local classes with the same Dieudonné realization used for the
differences. Retain `Z` and the lift with the rational intertwiner and
pullback equation from `ChangedBy` to obtain `VirtualOccurrence`.

This is the logical assembly of the sufficiency argument of R. Kottwitz,
*Points on some Shimura varieties over finite fields*, JAMS 5 (1992),
Lemma 18.1, printed pp. 437–440, especially the change of polarization
on pp. 439–440 (`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`).
The two existence and correction results are hypotheses of this reduction.
