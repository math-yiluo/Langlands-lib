# Completeness of wave packets (Delorme 2023, Theorem 7.9)

`Langlands.Global.relativeWavePacketCompleteness` proves `RelativeWavePacketCompletenessStatement`,
stated in the module `Langlands.Global.AdelicSpectralDecompositionReduction`. The proof uses the following results on the full adelic quotient. `AdelicEisensteinImaginaryHolomorphyProof`, `AdelicTemperedWavePacketVanishingProof` and `AdelicWavePacketCompletenessProof` supply the holomorphy, vanishing and full completeness theorems.

| Theorem | Statement | Module of the statement |
| --- | --- | --- |
| `eisensteinImaginaryAxisHolomorphy` | `EisensteinImaginaryAxisHolomorphyStatement` | `AdelicEisensteinImaginaryHolomorphyStatement` |
| `wavePacketRapidDecay` | `WavePacketRapidDecayStatement` | `AdelicWavePacketCompletenessReduction` |
| `wavePacketOrthogonalTranslation` | `WavePacketOrthogonalTranslationStatement` | `AdelicWavePacketCompletenessReduction` |
| `temperedWavePacketVanishing` | `TemperedWavePacketVanishingStatement` | `AdelicWavePacketCompletenessReduction` |
| `wavePacketCompleteness` | `WavePacketCompletenessStatement` | `AdelicWavePacketCompletenessStatement` |

All module names in this page are in the namespace `Langlands.Global` unless they say otherwise.

## Statement

Take the common data of `SpectralDecompositionStatement` over a number field \(F\): a connected
reductive group \(G\), a maximal compact subgroup \(K\) of \(G(\mathbb A)\), a closed matrix
embedding with its smoothness and differential-commutator data, a minimal parabolic \(P_0\) with
Iwasawa coverage by \(K\), and the canonical quotient
\([G] = A_G^\infty G(F)\backslash G(\mathbb A)\) with its quotient Haar measure. Let
\(f \in L^2([G])\). If
\[
  \int_{[G]} f(y)\,\overline{\Theta(y)}\,dy = 0
\]
for every square-integrable wave packet \(\Theta\) of every presented standard parabolic
\(P \supseteq P_0\), then \(f = 0\) almost everywhere. The statement's Markdown page lists every
hypothesis and explains the correspondence with Delorme's Theorem 7.9 (the image of Lapid's
isometry \(\bar E\) is all of \(L^2\)) and with the surjectivity half of Arthur's Theorem 7.2(b).

`WavePacketCompletenessStatement` is the same completeness for the wave packets of all presented
parabolics on \(G(F)\backslash G(\mathbb A)\), with the full Haar quotient measure.

## Proof

The proof composes Library theorems. The Lean route follows the reductions of the Library, which
arrange Delorme's §§5–7 into separate statements.

1. **Holomorphy on the imaginary axis** (`eisensteinImaginaryAxisHolomorphy`, Lapid 2011,
   Proposition 6). `eisensteinImaginaryAxisHolomorphyReduction` (module
   `AdelicEisensteinImaginaryHolomorphyReduction`) takes three inputs:
   - the joint root-hyperplane property of the continued Eisenstein series,
     `eisensteinJointRootHyperplane` at universe `0` (module
     `AdelicEisensteinJointRootHyperplaneProof`);
   - the norm bound for bounded wave packets (Lapid 2011, Lemma 10). It is
     `boundedWavePacketNormBound_of_local` (module `BoundedWavePacketReduction`) applied to the
     local norm bound `localWavePacketNormBound` (module `LocalWavePacketNormBoundProof`) and to
     `inducedInnerProductSesquilinear` (module `InducedInnerProductSesquilinearProof`);
   - `iwasawaCompatibleMeasureExistence` (module `AdelicIwasawaCompatibleMeasureProof`).
2. **Rapid decay** (`wavePacketRapidDecay`, Delorme 2023, Proposition 5.4). The theorem
   `eisensteinTruncationImaginaryInputs` (module `AdelicEisensteinTruncationImaginaryInputs`) is
   applied to the local inner product formula `localWavePacketInnerProduct` (module
   `AdelicLocalWavePacketProof`). The third component of its conclusion is decay of wave packets
   on Siegel sets, `WavePacketSiegelDecayStatement`. `wavePacketRapidDecay_of_siegel` (module
   `AdelicWavePacketRapidDecaySiegelReduction`) combines it with `siegelDominatedIntegrability`
   (module `AdelicSiegelDominatedIntegrabilityProof`).
3. **Orthogonal translation** (`wavePacketOrthogonalTranslation`, Delorme 2023, Theorem 6.1 and
   Lemma 6.2). `inducedConvolutionFiniteSpanReduction` (module
   `AdelicInducedConvolutionFiniteSpanReduction`) takes `inducedConvolutionUniformCenterIdeal`
   (module `AdelicInducedConvolutionCenterProof`) and Harish-Chandra finiteness for parabolics,
   `Langlands.Automorphic.GroupSchemeFunctions.parabolicHarishChandraFiniteness` at universe `0`
   (module
   `Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof`). `wavePacketConvolutionReduction`
   (module `AdelicWavePacketConvolutionReduction`) combines that finite-span result with
   `eisensteinMeromorphicContinuation` at universe `0` (module `AdelicEisensteinContinuationProof`)
   and the holomorphy of step 1. `wavePacketOrthogonalTranslation_of_reduction` (module
   `AdelicWavePacketTranslationReduction`) concludes, with `rightTranslationTestFunctionSeparation`
   (module `RightTranslationTestFunctionSeparationProof`) and the rapid decay of step 2.
4. **Tempered vanishing** (`temperedWavePacketVanishing`, Delorme 2023, §7 and the end of the
   proof of Theorem 7.9). `temperedWavePacketVanishing_of_weakConstantTerms` (module
   `AdelicTemperedVanishingReduction`) takes two theorems:
   - `wavePacketWeakConstantTermOrthogonality` (Delorme's Lemma 7.11, module
     `AdelicWavePacketWeakConstantTermOrthogonalityProof`): the weak constant terms of a form
     orthogonal to all wave packets satisfy the condition defining
     \(\mathcal A^{\mathrm{temp},c}_P(G)\);
   - `temperedWeakConstantTermVanishing` (module `AdelicTemperedWeakConstantTermVanishingProof`):
     a form whose weak constant terms all satisfy that condition vanishes.
5. **Completeness on \(G(F)\backslash G(\mathbb A)\)** (`wavePacketCompleteness`).
   `wavePacketCompleteness_of_reduction` (module `AdelicWavePacketCompletenessReduction`) combines
   steps 2–4 with the spectral witness `spectralWitness` (the abstract form of Delorme's
   Lemma 7.10, module `AdelicSpectralWitnessProof`). A nonzero \(f\) orthogonal to all wave packets
   would give a nonzero automorphic form orthogonal to them, which step 4 excludes.
6. **Completeness on \([G]\)** (`relativeWavePacketCompleteness`). `relativeWavePacketCompleteness_of_full`
   (module `AdelicRelativeWavePacketCompletenessComposition`) derives the relative statement from
   step 5 and the rapid decay of step 2. Its Markdown page describes the passage from
   \(G(F)\backslash G(\mathbb A)\) to \([G]\) and from all presented parabolics to the standard
   ones.

The Markdown pages of the modules named above describe their own proofs. The module uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- P. Delorme, [*On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107),
  Advances in Mathematics 426 (2023), 109107: Proposition 5.4 (p. 20), Theorem 6.1 and Lemma 6.2
  (p. 22), Lemmas 7.10 and 7.11 and Theorem 7.9 (pp. 33–35).
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Mathematics Proceedings 13 (2011): Proposition 6, and Lemma 10 with the bound (19)
  (§8, p. 329).
- J. Arthur, *An introduction to the trace formula*, Clay Mathematics Proceedings 4 (2005):
  Theorem 7.2(b), p. 35.
