# Weak constant terms of forms orthogonal to all wave packets (Delorme 2023, Lemma 7.11)

`Langlands.Global.wavePacketWeakConstantTermOrthogonality` proves
`WavePacketWeakConstantTermOrthogonalityStatement`, stated in the module
`Langlands.Global.AdelicTemperedVanishingReduction`.

## Statement

Let \(G\) be a connected reductive affine group scheme, locally of finite type, over a number
field \(F\). Take a maximal compact subgroup \(K\) of \(G(\mathbb A)\), a closed matrix
embedding with its smoothness and differential-commutator data, and a standard parabolic
family whose minimal member has Iwasawa coverage by \(K\). Let \(\mu_G\) be the quotient of Haar
measure on \(G(F)\backslash G(\mathbb A)\). Let \(\Phi\) be a logarithmically square-integrable
automorphic form with
\[
  \int_{G(F)\backslash G(\mathbb A)} \Phi(y)\,\overline{\Theta(y)}\,d\mu_G(y) = 0
\]
for every wave packet \(\Theta\). Let \(P = MN\) be a standard parabolic of the family and
\(\psi = \Phi_P^w\) a weak constant term of \(\Phi\) along \(P\), taken with respect to the
inverse image of \(K\) in \(G(F_\infty)\). Then \(\psi\) satisfies
`StandardParabolicFamily.IsSquareIntegrableOrthogonal`, the condition defining
\(\mathcal A^{\mathrm{temp},c}_P(G)\) after Delorme (3.7). For every square-integrable inducing
form \(\varphi\) of \(P\) (for \(K\) and the embedding) and every \(x\) in the positive split
component \(\mathfrak A_P\),
\[
  \int_K \int_{M(F)\backslash M(\mathbb A)^1} \varphi(x m k)\,\overline{\psi(x m k)}\,dm\,dk
\]
converges absolutely and equals zero. The statement's Markdown lists every hypothesis.

This is the conclusion of Delorme's Lemma 7.11, reached through Theorem 7.1, Lemmas 7.2–7.7 and
Proposition 7.8, as used at the end of the proof of Theorem 7.9.
`temperedWavePacketVanishing_of_reduction` in the same module as the statement combines it with
`MinimalParabolicStandardFamilyStatement` and `TemperedWeakConstantTermVanishingStatement`.

## Proof

The proof applies the Bruhat assembly `wavePacketWeakConstantTermOrthogonality_of_bruhat`
(module `Langlands.Global.AdelicProperTargetBruhatOrthogonality`) and supplies its eight premises
from Library theorems.

1. `eisensteinTruncationImaginaryInputs` (module
   `Langlands.Global.AdelicEisensteinTruncationImaginaryInputs`), applied to the local inner
   product formula for wave packets `localWavePacketInnerProduct` (module
   `Langlands.Global.AdelicLocalWavePacketProof`), gives three statements:
   - the weak Bruhat constant-term formula `EisensteinWeakBruhatConstantTermStatement`
     (Delorme (4.3));
   - continuation of Eisenstein series with a domain of holomorphy containing the imaginary
     axis, `EisensteinImaginaryContinuationStatement`;
   - Siegel decay of wave packets, `WavePacketSiegelDecayStatement`.
2. `wavePacketRapidDecay_of_siegel` (module
   `Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction`) turns Siegel decay and
   `siegelDominatedIntegrability` (module `Langlands.Global.AdelicSiegelDominatedIntegrabilityProof`)
   into rapid decay of wave packets, `WavePacketRapidDecayStatement`.
3. The other premises are proved theorems:
   - `eisensteinMeromorphicContinuation`, at universe `0` (module
     `Langlands.Global.AdelicEisensteinContinuationProof`);
   - `weakConstantTermComponentPairingIntegrable` (module
     `Langlands.Global.AdelicWeakConstantTermComponentPairingIntegrableProof`);
   - `eisensteinTemperedTruncationEstimate`, Delorme's Theorem 7.1 (module
     `Langlands.Global.AdelicEisensteinTemperedTruncationEstimateProof`);
   - `intertwiningSquareIntegrableExpansion`, the finite square-integrable expansion of
     intertwining operators (module `Langlands.Global.LocalWavePacketMainTermLimitProof`);
   - `properEisensteinNormOneOrthogonality`, the norm-one form of Delorme (4.6) (module
     `Langlands.Global.AdelicProperEisensteinNormOneOrthogonalityProof`).

The Markdown page of `Langlands.Global.AdelicProperTargetBruhatOrthogonality` describes the
assembly. Its proper-target step applies (4.6) to each full-source Bruhat summand whose
intersection parabolic is proper inside the target Levi. The assembly combines this step with
the weak Bruhat formula, the equal-Levi assembly and the characteristic truncation limit. It
then transfers orthogonality and absolute convergence from the reference compact of Theorem 7.1
to the compact \(K\) of the statement. The Markdown pages of the modules named above describe
their own proofs. The Lean proof follows the Library's reductions rather than Delorme's text
line by line.

## Source

P. Delorme, [*On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107),
Advances in Mathematics 426 (2023), 109107:

- §4.1, (4.1)–(4.3), pp. 16–17;
- §4.2, (4.6), pp. 17–18;
- §7, Theorem 7.1, pp. 25–26;
- Lemmas 7.2–7.7, pp. 26–32;
- Lemma 7.11, p. 35.
