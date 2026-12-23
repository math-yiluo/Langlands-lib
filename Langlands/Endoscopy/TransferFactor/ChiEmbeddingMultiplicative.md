# Multiplicativity of the χ-data embeddings (Langlands–Shelstad §2.6)

Module `Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicative`. It imports
`Langlands.Endoscopy.TransferFactor.DeltaIIITwo` (for `IsGaloisRootPairing`) and
`Langlands.Endoscopy.TransferFactor.DualTitsCocycle` (for `DualTits.SimpleLifts`), and through
them `Langlands.Endoscopy.TransferFactor.ChiEmbedding` (for `IsDualSplitting` and
`IsChiEmbedding`).

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6 (p. 19): the χ-data embedding `ξ_T(w) = r_p(w) n(ω_T(σ)) × w` of `ᴸT` in `ᴸG` is a
homomorphism. LS derive this from Lemma 2.5.A (`∂ r_p = t_p`) and the product law of the Tits
representatives, Lemma 2.1.A (`n(ω) n(ω') = t(ω, ω') n(ω ω')`, twisted by the Galois action).

## Statement

`ChiEmbeddingMultiplicativeStatement.{u, v, w, x, y}` quantifies over:

- a group `W : Type u` (for LS the Weil group), a matrix model `grp ⊆ GL_n(ℂ) × W` of an L-group,
  a group `Γ : Type y` and a homomorphism `q : W →* Γ`;
- a finite reduced root pairing `P : RootPairing ι ℤ X Y` (`ι : Type v`, `X : Type w`,
  `Y : Type x`; for LS the roots of a maximal torus `T`) with a base `b`, and representations
  `ρX`, `ρY` of `Γ` compatible with `P` (`IsGaloisRootPairing`);
- `χ : X → W → ℂˣ`, and a Γ-splitting `(j, x, s₀)` of `grp` (`IsDualSplitting`) whose simple
  dual Tits elements are unique and satisfy the braid relations (`DualTits.SimpleLifts`).

Its conclusion: every `c` with `IsChiEmbedding grp P b ρX ρY q χ j x s₀ c` satisfies
`c (w * w') = c w * c w'` for all `w, w'`.

## Notes

- `IsChiEmbedding` already contains `IsWeilChiDatum` for `χ` and the choices of LS (2.5); the
  statement adds no hypothesis on `χ`. It uses no continuity.
- With `ChiEmbeddingConjugacyStatement` of `Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacy`
  (any two such `c` are conjugate by `j(T̂)`), it gives the two halves of
  `IsChiEmbeddingCoherent`.
- The file states the result and does not prove it.
