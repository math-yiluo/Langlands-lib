# Langlands–Shelstad Theorem 3.7.A, transport step, Weil-type group

Module `Langlands.Endoscopy.TransferFactor.WeilDeltaZeroTransportProof`.

The source is R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann.
278 (1987), proof of Theorem 3.7.A (p. 28) and the remark after it (p. 29), with Lemmas 3.2.B (p. 22),
3.3.B (p. 24), 3.4.A (p. 26), the remark before Lemma 3.5.A (p. 27) and §3.6 (p. 28).

This module proves `Weil.DeltaZeroTransportStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`) as `Weil.deltaZeroTransport`. Fix
quasi-split `G`, data satisfying `Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G`
and admissible choices `c`, `c'` for `(γ_H, γ_G)` (`IsQuasiSplitChoice`). Keep the tori,
admissible embedding and point of `c'`. One can choose `a`-data, χ-data (`chi`, `weilChi`),
`s_T`, root data with bases, an embedding `T̂ → Ĝ` and root homomorphisms for these tori
so that the resulting choice is admissible and has the same `deltaZero` as `c`.

## Proof

The proof applies `Weil.deltaZeroTransportConditional` (module `WeilTransportConditionalProof`).
Its first input is `Weil.deltaIChoiceValueEq` (module `WeilDeltaIComparison`), which uses the
root datum of the choice to identify any value of `Δ_I` with `deltaI`.

The other two inputs concern `Δ_III₂`. First, `Weil.deltaIIITwoChoicePinnedFromRepin`
applies `Cover.PinnedDualGroup.repin` with the root datum identifications from
`Weil.deltaIIITwoChoiceRootDatum` to realize the two splittings by pinned dual groups.
Then `Weil.deltaIIITwoChoiceCoherenceFromPinned` uses `ChiChoiceChange.chiChoiceChange`
and the results `simpleTitsExists`, `simpleTitsUnique` and `braid` for pinned dual groups
to establish multiplicativity and conjugacy of the χ-data embeddings on both sides.
From this coherence `Weil.deltaIIITwoFromCoherence` proves that the functions `a` are
cocycles representing a single class (first projection) and that the resulting value of
`Δ_III₂` is unique (second projection). The conditional theorem takes the value
comparison before the cocycle statement.

`Weil.deltaZeroTransportConditional` composes `Weil.deltaZeroTransportReduction` (module
`WeilTransportReduction`) with the transport and centralizer results described below.

## The route, and how each factor changes

As in LS, the two admissible embeddings are conjugate over `K`. `Weil.deltaZeroTorusTransportReduction`
(module `WeilTorusTransportProof`) turns this into `F`-isomorphisms `φ : T ≅ T'`,
`φ_sc : T_sc ≅ T'_sc` and `ψ : T_H ≅ T'_H` compatible with the embeddings and carrying `γ_T` to
`γ_{T'}` (`IsChoiceTransport`). LS obtain the conjugating element `g` from the A(T)-conjugacy of
admissible embeddings. The Library derives the existence of `φ` from the conjugating elements in
the `Δ_III₁` values of `c` and `c'`, the centralizer conditions
(`Weil.choiceCentralizerLeTorus`, `Weil.endoscopicCentralizerLeTorus`) and a Weyl group argument
that uses `Weil.endoscopicRootCorrespondence` (module `WeilEndoscopicRootCorrespondence`). The remaining
choices of `c` are transported along these isomorphisms by `Weil.deltaZeroAlongTransportReduction`
(module `AlongTransportProof`). The five factors then compare as follows.

- **`Δ_I` and `Δ_III₁` (LS Lemmas 3.2.B and 3.4.A).** In LS, `Δ_I` is multiplied by
  `⟨g_T, s_T⟩⁻¹` (Lemma 3.2.B, from (2.3.4)) and `Δ_III₁` by `⟨g_T, s_T⟩` (Lemma 3.4.A). The
  Lean proof computes their product directly. Write `inv` and `inv'` for the torus cohomology
  classes of the conjugating cocycles used for `Δ_III₁`, and `λ` and `λ'` for the splitting invariants.
  `Weil.deltaIDeltaIIIOneTransport` (module `DeltaIDeltaIIIOneTransportProof`) constructs a
  splitting cocycle giving `λ' = φ_sc(λ) · φ_sc(inv)⁻¹ · inv'`. Pairing with the transported
  restriction of `s_T` defines a character `χ`. By naturality the new `Δ_I` value is
  `v₁' = χ(λ') = v₁ v₃ χ(inv')`, where `v₁` and `v₃` are the original values of `Δ_I`
  and `Δ_III₁`. The new `Δ_III₁` value is `v₃' = χ(inv')⁻¹`, so `v₁' v₃' = v₁ v₃`.
- **`Δ_II` (LS Lemma 3.3.B).** The character values of `γ_{T'}` at the transported roots
  are those of `γ_T`, giving the same product (`IsChoiceTransport.deltaIIOf_eq`).
- **`Δ_III₂` (remark before LS Lemma 3.5.A, transport of structure, (2.6.4)).** Every
  value of `Δ_III₂` for `c` is a value for the transported choices (`IsDeltaIIITwoValue.transport`).
  The Library compares the pairings for `T` and `T'` through the field `correspondence.natural` of
  `Weil.IsQuasiSplitTransferData`, which applies to 1-cocycles. The cocycle property of the
  functions `a` of LS §3.5 is the first part of `Weil.DeltaIIITwoChoiceCocycleClassStatement`.
- **`Δ_IV` (LS §3.6).** Reindexing the products in the Weyl discriminants along the transport
  preserves this factor (`IsChoiceTransport.deltaIVOf_eq`).

The Library's `deltaZero` picks the values of `Δ_I`, `Δ_III₁` and `Δ_III₂` by `Exists.choose`.
`Weil.DeltaIChoiceValueEqStatement`, `Weil.DeltaIIITwoChoiceValueEqStatement` and the Library
theorem `deltaIIIOneValueEq` identify these chosen values with the values above, for `c` and for
the transported choices. This step has no counterpart in LS.
