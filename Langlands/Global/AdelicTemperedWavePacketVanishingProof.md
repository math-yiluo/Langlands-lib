# Vanishing of tempered automorphic forms orthogonal to the wave packets

The theorem `Langlands.Global.temperedWavePacketVanishing` in
`Langlands.Global.AdelicTemperedWavePacketVanishingProof` proves
`Langlands.Global.TemperedWavePacketVanishingStatement`. The target in
`Langlands.Global.AdelicWavePacketCompletenessReduction` concerns a number field `F`, a connected
reductive `G` over `F`, a maximal compact subgroup `K ⊆ G(𝔸)` with `P₀(𝔸) K = G(𝔸)` for some minimal
parabolic `P₀`, and a closed matrix embedding `rho`. Every automorphic form `Φ` on `G(F) \ G(𝔸)`
with a unitary `A_G`-character and `Φ / σ_{[G]}^m ∈ L²([G])` for some `m`
(`IsLogSquareIntegrableAutomorphicForm`) that is orthogonal to every wave packet (`IsWavePacket`)
vanishes at every point of `G(𝔸)`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023) 109107
(registered as `delorme-2023-spectral-theorem-langlands`). The published PDF
`Delorme--On the spectral theorem of Langlands--2023.pdf` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
Page 35 gives Lemma 7.11 and the concluding vanishing argument in Theorem 7.9, using Lemma
3.10(ii) on pp. 15–16.

## Proof (as implemented)

The proof applies `temperedWavePacketVanishing_of_weakConstantTerms`
(`Langlands.Global.AdelicTemperedVanishingReduction`) to two theorems.

- `wavePacketWeakConstantTermOrthogonality`
  (`Langlands.Global.AdelicWavePacketWeakConstantTermOrthogonalityProof`) turns wave-packet
  orthogonality into integrable and vanishing pairings of every weak constant term `Φ_P^w`
  with every test in `A^2_P` on each positive split slice.
- `temperedWeakConstantTermVanishing`
  (`Langlands.Global.AdelicTemperedWeakConstantTermVanishingProof`) uses this orthogonality
  at all standard parabolics to deduce pointwise vanishing.

The reduction uses `minimalParabolicStandardFamily` to identify the given minimal parabolic
with the minimal member `P_∅` of a compatible family of standard parabolics. It transports
`IsIwasawaCompact` along equality of the parabolic ranges, then applies the two theorems in
sequence.
