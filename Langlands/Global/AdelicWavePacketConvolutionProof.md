# Convolution stability of wave packets

Module `Langlands.Global.AdelicWavePacketConvolutionProof` proves
`Langlands.Global.WavePacketConvolutionStatement` (module
`Langlands.Global.AdelicWavePacketTranslationReduction`) as the theorem
`Langlands.Global.wavePacketConvolution`.

## Statement

Every wave packet `Θ` of `WavePacketCompletenessStatement` (the predicate `IsWavePacket`) is
left `G(F)`-invariant: `Θ(γ g) = Θ(g)` for `γ ∈ G(F)`. For every continuous, compactly
supported, left `K_∞`-finite function `φ` on `G(𝔸)` that is invariant under left translation by
an open subgroup of `G(𝔸_f)` (`IsLeftFiniteTestFunction`), the right convolution
`x ↦ ∫_{G(𝔸)} φ(h) Θ(x h) dh` is again a wave packet.

## Proof

The Lean proof is one closed term. It applies the reduction `wavePacketConvolutionReduction`
(module `Langlands.Global.AdelicWavePacketConvolutionReduction`), which proves

```
EisensteinMeromorphicContinuationStatement.{0} → EisensteinImaginaryAxisHolomorphyStatement →
  InducedConvolutionFiniteSpanStatement → WavePacketConvolutionStatement
```

Each premise is supplied as follows.

1. `EisensteinMeromorphicContinuationStatement`: the meromorphic continuation of Eisenstein
   series in its Fréchet form (Bernstein–Lapid 2024, Theorem 2.3 (1), with the Corollary of
   §8.6). This is `eisensteinMeromorphicContinuation` (module
   `Langlands.Global.AdelicEisensteinContinuationProof`), used at universe `0`.
2. `EisensteinImaginaryAxisHolomorphyStatement`: Lapid 2011, Proposition 6. The continued
   Eisenstein series of `φ ∈ A^2_P` has a meromorphic continuation whose domain of holomorphy
   contains the imaginary parameters `i(X^*(P) ⊗ ℝ)`. It is obtained by composing four Library
   theorems, following Lapid's derivation of Proposition 6 from Lemma 10 and of Lemma 10 from
   Proposition 2:
   - `localWavePacketInnerProduct` (module `Langlands.Global.AdelicLocalWavePacketProof`)
     proves `LocalWavePacketInnerProductStatement`, Lapid's Proposition 2 (formula (4)) for
     smooth wave packets whose coefficients are supported where the continued Eisenstein series
     are holomorphic.
   - `localWavePacketNormBoundReduction` (module
     `Langlands.Global.LocalWavePacketNormBoundReduction`) turns it into
     `LocalWavePacketNormBoundStatement`, the bound (19) of Lapid's Lemma 10 for such wave
     packets. Its other premises are `intertwiningSquareIntegrableExpansion` and
     `intertwiningImaginaryUnitarity` (both from module
     `Langlands.Global.LocalWavePacketMainTermLimitProof`): finite expansions of the intertwined
     vectors `M(w, λ)v` in `A^2_{P'}`, and the unitarity of these expansions on the imaginary
     axis. The last premise is `inducedInnerProductGram` (module
     `Langlands.Global.AdelicInducedInnerProductGramProof`): Gram sums of `(·,·)_P` are
     nonnegative and vanish exactly on zero combinations.
   - `boundedWavePacketNormBound_of_local` (module `Langlands.Global.BoundedWavePacketReduction`)
     extends the bound from smooth to bounded measurable coefficients, which gives
     `BoundedWavePacketNormBoundStatement`. It uses the sesquilinearity of `(·,·)_P` on finite
     combinations (`inducedInnerProductSesquilinear`, module
     `Langlands.Global.InducedInnerProductSesquilinearProof`).
   - `eisensteinImaginaryAxisHolomorphyReduction` (module
     `Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction`) derives Proposition 6.
     Its inputs are the joint root-hyperplane form of the continuation
     (`eisensteinJointRootHyperplane`, module
     `Langlands.Global.AdelicEisensteinJointRootHyperplaneProof`, Bernstein–Lapid,
     Theorem 2.3 (1) and (6)), the bound of Lemma 10 from the previous step, and the existence
     of an Iwasawa-compatible Haar measure on `M(𝔸)` (`iwasawaCompatibleMeasureExistence`,
     module `Langlands.Global.AdelicIwasawaCompatibleMeasureProof`).
3. `InducedConvolutionFiniteSpanStatement`: for `v ∈ A^2_P` and `φ` satisfying
   `IsLeftFiniteTestFunction`, the functions `I(λ, φ) v` lie in the span of finitely many
   elements of `A^2_P` with entire coefficients (Mœglin–Waldspurger I.2.17 and IV.1.7 (*)).
   This is `inducedConvolutionFiniteSpan` (module
   `Langlands.Global.AdelicInducedConvolutionFiniteSpanProof`).

## Provenance

The route is the one recorded for `WavePacketConvolutionStatement` in
`AdelicWavePacketTranslationReduction.md` and implemented in
`AdelicWavePacketConvolutionReduction.md`: Arthur 2005, §7 (the operator `I_P(λ, y)` on p.33
and the identity `E(x, I_P(λ, y) φ, λ) = E(x y, φ, λ)` on p.34); Mœglin–Waldspurger II.1.5,
IV.1.7 (*) and the finiteness theorem quoted in I.2.17; Bernstein–Lapid 2024, Theorem 2.3;
Lapid 2011, Propositions 2 and 6 and Lemma 10. This module adds no mathematics of its own. It
only composes the Library theorems listed above.

## Declarations

| Declaration | Kind |
| --- | --- |
| `wavePacketConvolution` | theorem (proof of `WavePacketConvolutionStatement`) |
