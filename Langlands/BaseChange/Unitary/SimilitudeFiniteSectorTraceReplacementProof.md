# Finite-sector replacement for similitude traces

`similitudeFiniteSectorTraceReplacement` proves
`SimilitudeFiniteSectorTraceReplacement` for the supplied projected trace
functions and scalar. It uses `UnramifiedSimilitudeSphericalTraceReplacement`,
the fixed-level property `SimilitudeHyperspecialElementaryPairs`, and the two
finite expansions of the projected traces, with `SimilitudeFiniteTraceSpectrum.IsNormalized`
providing the hypotheses on their representations and generators.

The proof multiplies each lower spectral coefficient by the comparison scalar.
At a regular elementary pair, the fixed-level property permits substitution
of both spectral expansions. Distributing the scalar over the lower sum gives
the elementary trace identity required by the local replacement hypothesis.
For a spherical norm pair, hyperspecial bi-invariance restricts to the smaller
levels, so the two expansions identify the resulting sums with the projected
traces of the spherical pair.

The procedure of applying the local trace comparison to a finite family of
representations in a fixed archimedean sector appears in J.-P. Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. **61** (1990), Propositions 9 and 9′, pp. 527–528,
and §6, pp. 528–529 (`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`).
