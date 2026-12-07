# Lapid's Proposition 2 for smooth wave packets

Module `Langlands.Global.AdelicLocalWavePacketProof` proves
`Langlands.Global.LocalWavePacketInnerProductStatement` (module
`Langlands.Global.AdelicLocalWavePacketStatement`) as the theorem
`Langlands.Global.localWavePacketInnerProduct`.

## Statement

The statement is Lapid's Proposition 2 for wave packets in Lapid's space `W_P`. Take a number
field `F`, a connected reductive group `G` over `F`, and parabolic subgroups `P = MU` and
`P' = M'U'` with presentations. Consider wave packets `Θ = ∫ ∑_j c_j(x) E_j(i e(x)) dx` and
`Θ'` built from the continued Eisenstein series of finite families of vectors in `A^2_P` and
`A^2_{P'}`. Their coefficients `c_j`, `c'_j` are smooth and vanish outside compact sets `S`,
`S'` of coordinates. On the images `{i e(x) | x ∈ S}` and `{i e'(x) | x ∈ S'}` the continued
Eisenstein series and the coefficients of the finite expansions of the intertwined vectors
`M(w_t, λ)φ` in `A^2_{P'}` are holomorphic. Then `Θ` and `Θ'` are square integrable on
`G(F) \ G(𝔸)`, and

`(Θ, Θ') = ∫ ∑_t (M(w_t, λ)φ(λ), φ'(w_t λ))_{P'} dλ`,

where `w_t` runs over the given representatives of `Ω(P, P')`. The integral and the inner
product `(·,·)_{P'}` are normalised as in the statement.

## Proof

The Lean proof is one application of the reduction
`localWavePacketInnerProduct_of_standardInputs` (module
`Langlands.Global.LocalWavePacketStandardLimitProof`). That theorem proves
`LocalWavePacketInnerProductFromStandardInputsStatement`: six analytic statements together
imply `LocalWavePacketInnerProductStatement`. Each premise is a Library theorem:

1. `LocalTruncatedEisensteinFamilyUniformInnerProductStatement`: Lapid's Proposition 1
   (formula (2)) for holomorphic families of Eisenstein series, uniformly on compact sets of
   parameters with equal central components. It is
   `localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` (module
   `Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction`) applied to
   `localTruncatedEisensteinFamilyUniformAsymptotics` (module
   `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof`), which proves
   `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`.
2. `WavePacketMainTermLimitStatement`: the integral of the main term of (2) against the packet
   coefficients tends to the right side of (4) as the truncation parameter grows (Lapid, §8,
   p.328). This is `wavePacketMainTermLimit` (module
   `Langlands.Global.LocalWavePacketMainTermLimitProof`).
3. `EisensteinPointwiseContinuationStatement`: meromorphic continuation of Eisenstein series,
   evaluated at points of `G(𝔸)` (Bernstein–Lapid, Theorem 2.3 (1)). This is
   `eisensteinPointwiseContinuation` (module
   `Langlands.Global.AdelicEisensteinPointwiseContinuationProof`).
4. `EisensteinJointRootHyperplaneStatement`: near every parameter, a product of root forms
   times the continued Eisenstein series is jointly continuous in the parameter and the group
   variable, and holomorphic in the parameter (Bernstein–Lapid, Theorem 2.3 (1) and (6), with the
   Corollary in §8.6). This is `eisensteinJointRootHyperplane` (module
   `Langlands.Global.AdelicEisensteinJointRootHyperplaneProof`).
5. `IntertwiningSquareIntegrableExpansionStatement`: `M(w, λ)φ` is a finite combination of
   vectors in `A^2_Q` with meromorphic coefficients holomorphic on the imaginary axis (Lapid,
   §2, p.312, Working hypothesis). This is `intertwiningSquareIntegrableExpansion` (module
   `Langlands.Global.LocalWavePacketMainTermLimitProof`).
6. `TruncatedWavePacketStandardizationStatement`: the truncated wave-packet limit for standard
   parabolic subgroups implies its form for arbitrary presented parabolic subgroups. This is
   `truncatedWavePacketStandardization` (module
   `Langlands.Global.LocalWavePacketStandardReductionProof`).

Inside the reduction the premises are used in three steps.

- `truncatedStandardWavePacketLimitReduction` derives from premises 1–5 the limit of the
  truncated inner products `(Λ^T Θ, Λ^T Θ')` for standard parabolic subgroups, at one maximal
  compact subgroup. Premise 6 transports this limit to arbitrary presented parabolic subgroups.
- `localWavePacketSectionSomeCompact_of_limit` (module
  `Langlands.Global.LocalWavePacketSomeCompactReduction`) turns the limit into square
  integrability and formula (4) at that compact subgroup, by Lapid's Lemma 9 in
  measure-theoretic form (`fullQuotientTruncationPairing`).
- `localWavePacketSomeCompactChange` (module
  `Langlands.Global.LocalWavePacketSomeCompactChangeProof`) passes from that compact subgroup to
  every maximal compact subgroup with Iwasawa decompositions for both parabolic subgroups.

This follows Lapid's proof of Proposition 2 in §8 (p.328). Lemma 9 reduces the proposition to
the limit of truncated inner products. That limit comes from integrating the asymptotic formula
(2) against the packet coefficients: the error term vanishes in the limit, and the limit of the
main term is the right side of (4).

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
  On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed
  page + 9): §2, p.312 (Working hypothesis); §3, p.314 (the space `W_P` and Proposition 2);
  §8, p.328 (proof of Proposition 2).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), pp. 187–234, registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein` (journal pages): Theorem 2.3,
  p.191; §8.6, pp.225–226.
