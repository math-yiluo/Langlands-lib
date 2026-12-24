# The data of `Δ_III₂` along isomorphisms of lattices

Module `Langlands.Endoscopy.TransferFactor.DeltaIIITwoTransport`.

Source of the definitions: R. P. Langlands and D. Shelstad, *On the definition of transfer
factors*, Math. Ann. 278 (1987), §2.5 (χ-data and the embedding of `^L T`), §2.6 (the cocycle `a`
and Γ-splittings) and §3.5 (`Δ_III₂`). The remark before LS Lemma 3.5.A says that `Δ_III₂` is
unchanged under transport of structure; this module proves the Library form of that remark.

Fix isomorphisms `eι : ι ≃ ι'`, `eX : X ≃+ X'` and `eY : Y ≃+ Y'`.

## Root pairings

- `pairingTransport P eι eX eY` is `P.map eι eX eY`, the root pairing `P` on `(X, Y)` carried to
  `(X', Y')`. Its roots, coroots, pairing, reflections and coreflections are those of `P` carried
  along (`pairingTransport_root`, `pairingTransport_coroot`, `pairingTransport_toLinearMap`,
  `pairingTransport_reflection`, `pairingTransport_coreflection`); `pairingTransportEquiv` is the
  equivalence of root pairings.
- `baseTransport` carries a base of `P` to a base of the transported pairing; its support and its
  positive roots are those of the base carried along (`mem_baseTransport_support`,
  `basePositive_transport`, `mem_pairingRootFinset_transport`).
- `IsGaloisRootPairing.transport`, `IsRootSubpairing.transport`: Galois stability and the relation
  between the root pairing of `G` and that of the roots from `H` are preserved.

## The dual torus

- `dualCongr eY : Hom(Y, ℂ^×) ≃* Hom(Y', ℂ^×)`, `t ↦ t ∘ eY⁻¹`.
- `dualEmbeddingTransport eY j = j ∘ (dualCongr eY)⁻¹` replaces an embedding
  `j : T̂ → GL_n(ℂ)` by the embedding of the new dual torus with the same image.

## Γ-splittings and Tits elements

`IsDualSplitting.transport`, `isDualSimpleTitsElement_transport`, `IsDualTitsElement.transport`,
`IsGaloisWeylTwist.transport`: a splitting of `Ĝ` relative to `(j, base)` (LS §2.6), its simple
Tits elements, the Tits elements of Weyl group words and the Galois-twisted Weyl elements are the
same objects for the transported data, with the root homomorphisms reindexed by `eι`. The matrix
parts are unchanged.
The Weyl group words are compared through `weylProd_smul_transport` and
`weylProd_transport_eq_iff`.

## χ-data

`plusStabilizer_transport`, `pmStabilizer_transport`, `IsWeilChiDatum.transport`,
`IsChiChoice.transport`, `chiCochain_transport` and the lemmas before it: the stabilizers in `W`
of `α` and of `eX α` agree, so χ-data for the Weil-type group `W`, the choices of coset
representatives and the cochains built from them (LS §2.5) correspond.

## `Δ_III₂`

- `IsChiEmbedding.transport`: an embedding of `^L T` given by χ-data (LS §2.6) for the old data
  gives one for the transported data, with `χ` replaced by `a' ↦ χ(eX⁻¹ a')` and `j` by
  `dualEmbeddingTransport eY j`; the matrix parts `s₀` and `c` are unchanged.
- `IsDeltaIIITwoCocycle.transport`: the function `a : W → T̂` of LS §3.5 for the old data, carried by
  `dualCongr eY`, is the function for the transported data.
- `IsDeltaIIITwoValue.transport`: a value of `Δ_III₂` for the old data is a value for the
  transported data. A value is `pair a γ_T` for a function `a` satisfying `IsDeltaIIITwoCocycle`.
  The hypotheses are that the pairing `pair'` of the new torus satisfies `IsTorusPairing`, that
  every such `a` for the old data is a 1-cocycle (`IsDualCocycle`), and that
  `pair' (dualCongr eY ∘ a) γ_T' = pair a γ_T` for 1-cocycles `a`. The new function is
  `dualCongr eY ∘ a` (`IsDeltaIIITwoCocycle.transport`), so the value is the same number. The
  Galois stability of the transported root pairings and the subpairing condition come from the
  lemmas of the first section.
