# Changing `s_T`, the Borel subgroups and the Γ-splittings in `Δ_0` (statements)

Module `Langlands.Endoscopy.TransferFactor.SplittingChange`. Its proof of the reduction is in
`Langlands.Endoscopy.TransferFactor.SplittingChangeReduction`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §2.6 ((2.6.1), (2.6.2), Lemma 2.6.A), §3.5 and Theorem 3.7.A.

## Setting

Fix quasi-split transfer data (`IsQuasiSplitTransferData`) and admissible choices `c` for a pair
`(γ_H, γ_G)` (`IsQuasiSplitChoice`). The new choices `c'` are
`{c with sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom, rootHomH}`. They keep the
tori, the admissible embedding `T_H → T`, the point, the `a`-data and the χ-data, and they change
`s_T`, the root data of `T` in `G` and `H` with their bases (the Borel subgroups `B ⊇ T`,
`B_H ⊇ T_H`), the embedding `j : T̂ → Ĝ`, and the simple root homomorphisms of the Γ-splittings
of `ᴸG` (section `s₀`) and of `𝓗` (section `sH`). `DeltaZeroSplittingChangeStatement`
(module `Langlands.Endoscopy.TransferFactor.RelativeSteps`) says that `deltaZero` takes the same
value at `c` and `c'`.

## The transport statement

`DeltaIIITwoEmbeddingTransportStatement` states the transport of χ-data embeddings for admissible
choices `c`, `c'` as above. Every `cG` that is an `IsChiEmbedding` for the old Γ-splitting of
`ᴸG = L.group` (section `s₀`) is carried, by some `k` with `(k, 1) ∈ L.group` and
`j'(t) = k j(t) k⁻¹`, to `cG' = Int(k) ∘ cG`, which is an `IsChiEmbedding` for the new
splitting. Likewise every `cH` for `𝓗 = D.group` (section `sH`) is carried by some `kH` with
`(kH, 1) ∈ D.group`. The Weil-group characters `c.weilChi`, the root and cocharacter lattices with
their Galois actions, and the sections are those of `c`. This is LS (2.6.1), where the
Γ-splitting is replaced by a conjugate under a Γ-invariant element, together with Lemma 2.6.A,
where the Borel subgroup `B ⊇ T` is replaced by a Weyl conjugate `B' = Int(g⁻¹) B`, `g ∈ N(T̂)`,
and `ξ' = Int(g⁻¹) ∘ ξ`. LS state these for one χ-data embedding. The statement applies them to
`ᴸG` and to `𝓗` with the identifications `j`, `j'` of `T̂` fixed by `c` and `c'`, in the matrix
model of `Langlands.Endoscopy.TransferFactor.ChiEmbedding`.

## The reduction statement

`DeltaZeroSplittingChangeReductionStatement` says that three statements together imply
`DeltaZeroSplittingChangeStatement`:

* `DeltaIIITwoChoiceValueEqStatement` (module `Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`),
  the uniqueness of the value of `Δ_III₂` at admissible choices;
* `DeltaIIITwoChoiceCocycleClassStatement` (module `Langlands.Endoscopy.TransferFactor.DeltaIIITwoCocycleClass`),
  on the cocycle `a` of LS §3.5;
* `DeltaIIITwoEmbeddingTransportStatement`.

The reduction rests on two facts, proved in `SplittingChangeReduction`. First, `s_T` takes the
same value for `c` and `c'`, so `Δ_I`, `Δ_II`, `Δ_III₁` and `Δ_IV` do not change. Second, when
`ξ_T` and `ξ_{T_H}` are replaced by conjugates as in the transport statement, the cocycle `a` of
§3.5 that defines `Δ_III₂` changes only by a coboundary.
