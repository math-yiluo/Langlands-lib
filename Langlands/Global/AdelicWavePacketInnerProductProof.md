# Lapid's Proposition 2: square integrability and inner products of wave packets

Module `Langlands.Global.AdelicWavePacketInnerProductProof` proves
`Langlands.Global.WavePacketInnerProductStatement` (module
`Langlands.Global.AdelicWavePacketInnerProductStatement`) as the theorem
`Langlands.Global.wavePacketInnerProduct`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`: Proposition 2 (p.314), proved in
§8 (pp.328–330).

## Statement

Take a number field `F`, a connected reductive group `G` over `F`, and parabolic subgroups
`P = MU` and `P' = M'U'` with presentations. Let `Θ = ∫ ∑_j c_j(x) E_j(i e(x)) dx` and `Θ'`
be wave packets built from the continued Eisenstein series of finite families of vectors in
`A^2_P` and `A^2_{P'}`, with smooth compactly supported coefficients `c_j`, `c'_j`, where the
continued Eisenstein series and the coefficients of the finite expansions of the intertwined
vectors `M(w_t, λ)φ` in `A^2_{P'}` are holomorphic on all of `i𝔞_P^*`. Then `Θ` and `Θ'` are
square integrable on `G(F) \ G(𝔸)`, and

`(Θ, Θ') = ∫ ∑_t (M(w_t, λ)φ(λ), φ'(w_t λ))_{P'} dλ`,

where `w_t` runs over the given representatives of `Ω(P, P')`. The integral and the inner
product `(·,·)_{P'}` are normalised as in the statement module.

## Proof

The Lean proof is one application of two Library theorems:

- `Langlands.Global.wavePacketInnerProduct_of_local` (module
  `Langlands.Global.AdelicLocalWavePacketStatement`) proves that
  `LocalWavePacketInnerProductStatement` implies `WavePacketInnerProductStatement`.
  `LocalWavePacketInnerProductStatement` is Proposition 2 for coefficients that vanish outside
  a compact set `S` of coordinates, with holomorphy of the continued Eisenstein series and of
  the expansion coefficients required only on the image `{i e(x) | x ∈ S}`. Under the
  hypotheses of `WavePacketInnerProductStatement` these functions are holomorphic everywhere,
  so the reduction takes `S` to be the union of the topological supports of the coefficients
  `c_j` (compact, as a finite union of compact sets), and likewise for `c'_j`.
- `Langlands.Global.localWavePacketInnerProduct` (module
  `Langlands.Global.AdelicLocalWavePacketProof`) proves `LocalWavePacketInnerProductStatement`.
  That module's page describes its proof, which follows Lapid's proof in §8: Proposition 1
  (the asymptotic inner product formula for truncated Eisenstein series), integrated against
  the coefficients, with the truncation parameter tending to infinity.

So `wavePacketInnerProduct := wavePacketInnerProduct_of_local localWavePacketInnerProduct`.
