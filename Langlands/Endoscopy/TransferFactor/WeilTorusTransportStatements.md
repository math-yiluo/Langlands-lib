# Langlands–Shelstad Theorem 3.7.A, transport of tori, Weil-type group: statements

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §1.2–1.3 and the proof of Theorem 3.7.A (pp. 28–29).

The module `Langlands.Endoscopy.TransferFactor.WeilTorusTransportStatements` states two
propositions, in the namespace `Langlands.Endoscopy.TransferFactor.Weil`, and proves neither of
them. The fixed data are those of `Weil.IsQuasiSplitTransferData` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`): pinnings `dG`, `dH` of `G` and `H`
over `K`, and a homomorphism `ℓ : X_*(T̄_H) → X_*(T̄)` between the cocharacter lattices of their
pinned tori.

## `Weil.EndoscopicRootCorrespondenceStatement`

For data satisfying `Weil.IsQuasiSplitTransferData`, and every root index `j` of the pinning of
`H`, with root `β_j` and coroot `β_j^∨`, there is a root index `i` of the pinning of `G`, with root
`α_i` and coroot `α_i^∨`, such that

* `ℓ(β_j^∨) = α_i^∨`, and
* `⟨α_i, ℓ(y)⟩ = ⟨β_j, y⟩` for every `y ∈ X_*(T̄_H)`,

where the pairings are those of the root data `dG.toSplitPinning.rootDatum` and
`dH.toSplitPinning.rootDatum`.

This is the dual form of LS §1.2–1.3: `Ĥ` is a subgroup of `Ĝ` with the same maximal torus
`T̂_H = T̂`, every root of `Ĥ` with respect to `T̂` is a root of `Ĝ`, and its coroot in `Ĥ` is its
coroot in `Ĝ`. The roots of `Ĥ` are the coroots of `H`, the roots of `Ĝ` the coroots of `G`, and
the identification of `T̂_H` with `T̂` is the one given by `ℓ`. Consequently `ℓ` intertwines the
reflections: `ℓ ∘ s_{β_j} = s_{α_i} ∘ ℓ` on `X_*(T̄_H)`, so `ℓ` carries the Weyl group of `H`
into that of `G` (LS §1.3, `Ω_H ⊂ Ω`).

In `Weil.IsQuasiSplitTransferData` the field `dualG` makes `Ĝ` the complex points of a pinned dual
group of `(G, dG)` with torus embedding `jG`, the field `dualH` makes `Ĥ` that of a pinned dual
group of `(H, dH)` with torus embedding `jH`, both inside `GL_n(ℂ)`, and `IsCompatibleDualTori`
relates `jG` and `jH` through `ℓ`. The statement asks to derive the root correspondence from these
fields.

## `Weil.DeltaZeroTorusTransportReductionStatement`

The implication

`Weil.EndoscopicRootCorrespondenceStatement → Weil.DeltaZeroTorusTransportStatement`,

at one universe `u`. `Weil.DeltaZeroTorusTransportStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`) asks, for two admissible choices `c`, `c'`
and points `h, h'` of `G_sc(K)` conjugating `γ_G` to `γ_T` and `γ_{T'}`, for isomorphisms
`φ : T ≅ T'`, `φ_sc : T_sc ≅ T'_sc` and `ψ : T_H ≅ T'_H` over `F` satisfying
`IsChoiceTransport`. One of its conditions is that `φ` and `ψ` commute with the embeddings
`T_H → T` and `T'_H → T'`. Over `K`, after conjugation to the pinned tori, `φ` and `ψ` act on cocharacters by
elements of the Weyl groups of `G` and `H`. Comparing these two actions along `ℓ` uses that `ℓ`
intertwines the reflections of `H` with reflections of `G`, which is what
`Weil.EndoscopicRootCorrespondenceStatement` provides.
