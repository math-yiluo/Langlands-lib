# Decay of compressed actual semistandard wave packets along a nonconjugate Levi

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketCompressionDecay`.
The results use the proposition `InducedJacquetExponentGapStatement` as a
hypothesis `hgap`. The module does not prove that proposition.

Notation: `t = (p, O)` is an actual semistandard index with its unitary orbit.
`Q = L V` is another semistandard parabolic, presented by a cocharacter `λ`. The
point `b = λ(τ)`, with `τ^n → 0`, is central in `L` and is an Iwahori contraction
for a compact open `H` inside the source compact of `p`. `δ` is the modulus
`HaarModulus.closedRestrictCharacter` of `L` acting on `V`. `C` is first-factor
compression by `b` on the `H`-fixed sections (`componentFirstAction`), and `w` is
a section that is also fixed by the second copy of `H`.

## Results

- `norm_closedInverseHalfCharacter`: the complex inverse half character has norm
  `δ^{-1/2}`.
- `norm_compression_eigenvalue_le_sqrt_mul`: suppose the central exponents of the
  normalized Jacquet module of an admissible `A` are at most `r ≥ 0` at a central
  contraction `z`. Then every eigenvalue of compression by `z` has norm at most
  `δ(z)^{1/2} r`. This rewrites `norm_normalized_compression_hasEigenvalue_le`
  with the norm formula.
- `norm_inv_pow_smul_le`: an elementary scaling inequality.
- `exists_compression_eigenvalue_bound`: assume `hgap`, the rank and
  nonconjugacy hypotheses of VI.4.1(i), and admissibility of the induced
  representations. Then there is `θ < 1` such that, for every representative `A`
  of the orbit, all eigenvalues of compression by `b` on `(I_P^G A)^H` and on
  `(I_P^G Ǎ)^H` have norm at most `δ(b)^{1/2} θ`. Here `θ = max(r, 0)`, where `r`
  is the bound given by `hgap`.
- `exists_componentCoefficient_compression_bound`: under the same hypotheses,
  there are `B` and `Q ≥ 1` with
  `‖coef(C^n w)(ω)(b^n)⁻¹‖ ≤ δ(b)^n · B (1/2)^⌊n/Q⌋ (1/2)^⌊n/Q⌋` for every orbit
  point `ω`. This is `exists_unitaryOrbitCoefficient_compression_bound` with
  `c₀ = δ(b)^{1/2}`. It is instantiated with the actual compact data, the
  unitary coordinates of the Levi model, compactness of the orbit and of `P \ G`,
  and admissibility of the induced representations
  (`normalizedInductionFunctor_obj_isAdmissible`, `SmoothRep.isAdmissible_contragredient_iff`).
- `norm_componentPacket_le`: a uniform bound `Cv` on the coefficients and a bound
  `Wd` on the Plancherel density bound the actual packet by
  `Wd · Cv · η(orbit)`, where `η` is the source orbit measure. The packet is the
  density-weighted orbit integral of the coefficients.
- `tendsto_componentPacket_compression_zero`: under the hypotheses of VI.4.1(i),
  `δ(b)^{-n} f(C^n w)(b^n)⁻¹ → 0`, where `f` is the actual packet
  (`GlobalSynthesis.componentPacket`). The density is continuous on the compact
  orbit, hence bounded. The previous two results bound the sequence by a constant
  times `(1/4)^⌊n/Q⌋`.
- `exists_central_oppositeIwahoriContractionBasis`: for a semistandard index `q`
  presented by a cocharacter `λ`, there are a unit `τ` with `τ^n → 0` and a point
  `z` of the centre of the literal Levi `L(F)` such that `z = λ(τ)`. This `z` has an
  opposite Iwahori contraction basis for the literal radical, the literal Levi and
  the opposite dynamic radical. The proof transports
  `dynamic_oppositeIwahoriContractionBasis_cocharPoint` along the cocharacter
  presentation (`CocharacterPresentation.levi_eq`, `radical_eq`). Centrality is
  `commute_cocharPoint`.
- `constantTermInd_one_eq_zero_of_radicalLimit`: assume `hgap` and the published
  proposition `RadicalTruncationLimitStatement` at `t`, the normalized truncation
  (1)–(2) of VI.4.1. Assume also the rank and nonconjugacy hypotheses, and
  integrability of `u ↦ f(m u)` for a regular Haar measure on the radical. Then
  the normalized induced constant term `constantTermInd muU δ f 1 m` vanishes.
  The proof proceeds as follows.
  - The section `(1, m⁻¹) · v` is fixed by an open subgroup of `G × G`, since the
    section action is smooth.
  - The basis at `z = λ(τ)` gives a compact open `K` inside that subgroup and
    inside the source compact, for which `z` is an Iwahori contraction.
  - With `w = (1, m⁻¹) · v`, `C` the normalized compression by `z` on the
    `K`-fixed sections and `μ_V` the given radical Haar measure,
    `RadicalTruncationLimitStatement` says that
    `δ(m)^{1/2} μ_V(K ∩ V) δ(z)^{-n} f(C^n w)(z^{-n})` tends to the constant
    term at `m`. `tendsto_componentPacket_compression_zero` says that
    `δ(z)^{-n} f(C^n w)(z^{-n})` tends to `0`. Multiplying by the constants
    `δ(m)^{1/2}` and `μ_V(K ∩ V)`, the two limits agree (`tendsto_nhds_unique`).

## Mathematical origin

In Waldspurger (2003), proof of VI.4.1, printed p. 307, equation (1) supplies
the factor `δ(m)^{1/2}` of the normalized constant term, and equation (2)
truncates the radical integral with a section defined by an unnormalized
integral over `H ∩ V`. Writing that section through the normalized compact
compression `C` by `b` on the `H`-fixed sections contributes the factor
`μ_V(H ∩ V)`, where `μ_V` is the given radical Haar measure. The trace `H ∩ V`
of the smaller level `H` need not have mass one, unlike the trace of the common
source compact in I.1. So (1) and (2) express the constant term at `m` as the
limit of `δ(m)^{1/2} μ_V(H ∩ V) δ(b)^{-n} f(C^n w)(b^{-n})`, with
`w = (1, m⁻¹) · v`; this is `RadicalTruncationLimitStatement`. The source then
separates weak and positive parts.
Here the limit is shown to be zero directly. Under the rank and nonconjugacy
hypotheses, every central exponent of the Jacquet modules along `V` of
`I_P^G A` and of `I_P^G Ǎ` is strictly contracting at `b`. This is
`InducedJacquetExponentGapStatement`, the quantitative form of the emptiness of
`W(M'|G|M)` used on p. 309. So the compression eigenvalues on both factors of
`I_P^G E ⊗ I_P^G Ě` are at most `δ(b)^{1/2} θ`, and the coefficients decay
uniformly on the orbit.

[Waldspurger (2003), proof of VI.4.1, printed pp. 306–309](https://doi.org/10.1017/S1474748003000082)
