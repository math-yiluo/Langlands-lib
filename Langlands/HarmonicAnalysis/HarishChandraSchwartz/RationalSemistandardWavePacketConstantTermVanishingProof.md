# Vanishing of the lower nonconjugate constant term of a wave packet: proof

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTermVanishingProof`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

## Results

- `nonconjugateConstantTermVanishing` proves the target proposition
  `NonconjugateConstantTermVanishingStatement` (Waldspurger VI.4.1(i)) with no
  further hypotheses. It applies `nonconjugateConstantTermVanishing_of_exponentGap`
  to `inducedJacquetExponentGap`, the proof of `InducedJacquetExponentGapStatement`
  in `RationalSemistandardInducedJacquetExponentGapProof`.
- `nonconjugateConstantTermVanishing_of_radicalLimit` proves the target
  proposition `NonconjugateConstantTermVanishingStatement` (Waldspurger VI.4.1(i))
  from two propositions:
  - `InducedJacquetExponentGapStatement`, the uniform nonunitarity of the central
    exponents of `r_Q I_P^G B` and `r_Q I_P^G B̌` along a nonconjugate Levi of at
    most the source rank;
  - `RadicalTruncationLimitStatement` at every actual index, the normalized radical
    truncation (1)–(2) of the proof of VI.4.1.
- `nonconjugateConstantTermVanishing_of_exponentGap` proves the target proposition
  from `InducedJacquetExponentGapStatement` alone: the truncation limit holds at
  every actual index by `rationalSemistandardWavePacketRadicalLimit`.

## Proof

Fix the hypotheses of the target: an actual index `t`, a section `v`, a target
index `q` of at most the source rank whose Levi is not conjugate to the source
Levi, and translates `g ∈ G × G`. Let `f` be the Schwartz packet of `v` and let
`μ_V` be the radical Haar measure normalized by the source compact.

1. Integrability. `integrable_semistandard_radical`, applied to the Schwartz
   function `f`, gives integrability of `u ↦ f(x u y)` for all `x, y`. The
   conjunct of the target is the case `x = g.2⁻¹ m`, `y = g.1`, after
   reassociation.
2. Vanishing. By definition, the induced constant term at `g` is the constant
   term of the translate `translate g.1 g.2 f`. By
   `GlobalSynthesis.componentPacket_translate`, which gives
   `f_{g·v}(x) = f_v(g.2⁻¹ x g.1)`, this translate is the packet of the section `g · v`. It is therefore the induced
   constant term at `(1, 1)` of the packet of `g · v`.
   `constantTermInd_one_eq_zero_of_radicalLimit` shows that this vanishes at
   every `m ∈ L(F)`. It uses the cocharacter presentation `rs q` of `q` and the
   integrability from step 1, and its hypotheses are the two propositions above.

The proof of `constantTermInd_one_eq_zero_of_radicalLimit`
(`RationalSemistandardWavePacketCompressionDecay`) chooses the central
contracting point `b = λ_q(τ)`, a small Iwahori level `K` fixing the translated
section in both factors, and compares two limits. Let `w = (1, m⁻¹) · v`, let
`C` be the normalized compression by `b` on the `K`-fixed sections, and let
`μ_V` be the given radical Haar measure. The truncation statement identifies the
limit of `δ(m)^{1/2} μ_V(K ∩ V) δ(b)^{-n} f(C^n w)(b^{-n})` with the constant
term at `m`. The spectral estimate shows that the same sequence tends to `0`.
That estimate rests on the exponent gap, compression eigenvalues on both factors
of `I_P^G E ⊗ I_P^G Ě`, and uniform decay over the compact orbit.

## Relation to the source

Waldspurger (2003), proof of VI.4.1, printed pp. 306–309, splits the truncated
integral into a weak part and a positive part. He kills the weak part by
Proposition V.1.1 and the emptiness of `W(M'|G|M)`, and the positive part by the
uniform estimate (4). The proof here keeps the truncation (1)–(2) and replaces
the weak/positive decomposition by a single spectral bound: all central exponents
are uniformly contracting, which is the quantitative form of the emptiness of
`W(M'|G|M)`.

[Waldspurger (2003), VI.4.1 and its proof, printed pp. 306–309](https://doi.org/10.1017/S1474748003000082)
