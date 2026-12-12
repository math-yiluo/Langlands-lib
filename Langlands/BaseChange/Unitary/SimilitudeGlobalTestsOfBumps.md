# Global similitude tests from the stabilizing bumps

`similitudeStableBaseChangeGlobalTests_of_stabilizingBumps` derives
`SimilitudeStableBaseChangeGlobalTests D` under the hypothesis
`hBumps : SimilitudeStabilizingBumps D`. This hypothesis is the local
existence of a matching bump pair with nonzero orbital integrals at each
regular elliptic norm at the stabilizing place.

The proof obtains the two trace normalizations, the twist normalization and
the diagonal Haar comparison from `similitudeTraceNormalizations`. It
chooses the definite real charts at the given levels using
`similitudeArchimedeanChartsAtLevels`. The two archimedean theorems give
matching replacements and finite spectra in those charts. The given finite
match retains the stabilizing place and includes the regular elliptic
cutoff there, which supplies the hypotheses of
`similitudeGlobalTraceInputsOfCutoff`. The simple trace expansions thus
hold for the test pair in either mode at the prescribed place.

The archimedean and trace formula inputs implement the comparison in
Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de
base stable*, Duke Math. J. 61 (1990), §6, pp. 528–529. The local hypothesis
uses the stabilizing test condition of Clozel, *The fundamental lemma for
stable base change*, Duke Math. J. 61 (1990), Lemma 6.5, p. 289.
