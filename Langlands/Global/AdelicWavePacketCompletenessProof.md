# Completeness of wave packets of Eisenstein series

Module `Langlands.Global.AdelicWavePacketCompletenessProof`, namespace `Langlands.Global`. It
proves

```lean
theorem wavePacketCompleteness : WavePacketCompletenessStatement
```

with the statement unchanged and no further hypotheses.

## Statement

`Langlands.Global.WavePacketCompletenessStatement` (Delorme 2023, Theorem 7.9) says the
following. Let `G` be a connected reductive group over a number field `F`. Let `K` be a maximal
compact subgroup of `G(𝔸)` with `P₀(𝔸)K = G(𝔸)` for a minimal parabolic `P₀`. Let `μG` be the
measure on `[G] = G(F) \ G(𝔸)` induced by Haar measure on `G(𝔸)` and counting measure on
`G(F)`. Then every `f ∈ L²([G], μG)` orthogonal to every wave packet of Eisenstein series
vanishes almost everywhere. The statement and the predicate `IsWavePacket` are in
[`AdelicWavePacketCompletenessStatement`](AdelicWavePacketCompletenessStatement.md) and
[`AdelicWavePacketCompletenessReduction`](AdelicWavePacketCompletenessReduction.md).

## Proof

The proof applies `wavePacketCompleteness_of_reduction`
([`AdelicWavePacketCompletenessReduction`](AdelicWavePacketCompletenessReduction.md)) to four
theorems. Each one is obtained from theorems of the Library:

| Ingredient | Lean term | Source |
| --- | --- | --- |
| `SpectralWitnessStatement` | `spectralWitness` | Delorme Lemma 7.10 and the remark before it; Bernstein 1988 §3 |
| `WavePacketRapidDecayStatement` | `wavePacketRapidDecay_of_siegel wavePacketSiegelDecay siegelDominatedIntegrability` | Delorme Proposition 5.4 and (2.10) |
| `WavePacketOrthogonalTranslationStatement` | `wavePacketOrthogonalTranslation_of_reduction wavePacketConvolution rightTranslationTestFunctionSeparation` applied to the rapid decay theorem | Delorme Theorem 6.1 (Lapid 2011 Theorem 2) and Lemma 6.2; Arthur 2005 Theorem 7.2 |
| `TemperedWavePacketVanishingStatement` | `temperedWavePacketVanishing_of_weakConstantTerms wavePacketWeakConstantTermOrthogonality temperedWeakConstantTermVanishing` | Delorme Theorem 7.1, Proposition 7.8, Lemma 7.11, end of Theorem 7.9, Lemma 3.10 (ii) |

The sources are those that
[`AdelicWavePacketCompletenessReduction`](AdelicWavePacketCompletenessReduction.md) gives for the
four statements; Delorme is the paper of the provenance section.

The modules are:

- `spectralWitness`: [`AdelicSpectralWitnessProof`](AdelicSpectralWitnessProof.md);
- `wavePacketRapidDecay_of_siegel`:
  [`AdelicWavePacketRapidDecaySiegelReduction`](AdelicWavePacketRapidDecaySiegelReduction.md);
  `wavePacketSiegelDecay`: [`AdelicWavePacketSiegelDecayProof`](AdelicWavePacketSiegelDecayProof.md);
  `siegelDominatedIntegrability`:
  [`AdelicSiegelDominatedIntegrabilityProof`](AdelicSiegelDominatedIntegrabilityProof.md);
- `wavePacketOrthogonalTranslation_of_reduction`:
  [`AdelicWavePacketTranslationReduction`](AdelicWavePacketTranslationReduction.md);
  `wavePacketConvolution`: [`AdelicWavePacketConvolutionProof`](AdelicWavePacketConvolutionProof.md);
  `rightTranslationTestFunctionSeparation`:
  [`RightTranslationTestFunctionSeparationProof`](RightTranslationTestFunctionSeparationProof.md);
- `temperedWavePacketVanishing_of_weakConstantTerms`:
  [`AdelicTemperedVanishingReduction`](AdelicTemperedVanishingReduction.md);
  `wavePacketWeakConstantTermOrthogonality`:
  [`AdelicWavePacketWeakConstantTermOrthogonalityProof`](AdelicWavePacketWeakConstantTermOrthogonalityProof.md);
  `temperedWeakConstantTermVanishing`:
  [`AdelicTemperedWeakConstantTermVanishingProof`](AdelicTemperedWeakConstantTermVanishingProof.md).

The reduction argues by contradiction. The hypothesis of the target, quantified over the data of
a wave packet, is restated as orthogonality of `f` to every `Θ` with `IsWavePacket`. Suppose `f`
is not zero almost everywhere. Apply the spectral witness theorem to the family `W` of all wave
packets. The family is rapidly decreasing by the rapid decay theorem, and its orthogonal
complement is stable under right translation by the translation theorem. The witness theorem
gives an automorphic form `Φ`, not identically zero, with a unitary `A_G`-character,
`Φ / σ_{[G]}^m ∈ L²([G])` for some `m`, and `Φ` orthogonal to every wave packet. The tempered
vanishing theorem gives `Φ = 0`, a contradiction.

The routes of the individual ingredients, and where they depart from Delorme's, are described
on their own pages linked above.

## Provenance

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107, Theorem 7.9
and its proof (registered as `delorme-2023-spectral-theorem-langlands`). Completeness is the
step that, together with Lapid's isometry (E. Lapid 2011, Theorem 2, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`), gives the spectral decomposition
of `L²([G])` by Eisenstein series.
