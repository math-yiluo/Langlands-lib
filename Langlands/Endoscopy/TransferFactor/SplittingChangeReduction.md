# Changing `s_T`, the Borel subgroups and the Γ-splittings in `Δ_0` (the reduction)

Module `Langlands.Endoscopy.TransferFactor.SplittingChangeReduction`. It proves
`DeltaZeroSplittingChangeReductionStatement` of `Langlands.Endoscopy.TransferFactor.SplittingChange`
(`deltaZeroSplittingChangeReduction`).

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §2.6 ((2.6.1), (2.6.2), Lemma 2.6.A), §3.5 and Theorem 3.7.A.

## Setting

As in `Langlands.Endoscopy.TransferFactor.SplittingChange`: quasi-split transfer data
(`IsQuasiSplitTransferData`), admissible choices `c` for `(γ_H, γ_G)` (`IsQuasiSplitChoice`), and
admissible new choices `c' = {c with sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom,
rootHomH}`.

## `s_T` does not change

`sT_eq_of_isQuasiSplitChoice` proves `sT = c.sT` when `c` and `c'` are both admissible.
`IsQuasiSplitChoice.dualTorus_eq` writes each embedding `T̂ → Ĝ` as `jH` composed with the
transport of cocharacters by a conjugating isomorphism `e_H` from the torus of the pinning of `H`
onto `T_H`. For two conjugating isomorphisms `e`, `e'`, the automorphism `e' ≪≫ e.symm` of the
pinned torus is induced by a point normalizing it (`isNormalizingPoint_of_isConjugatingIso`). So
it moves each cocharacter by an element of the coroot span of the pinned root datum
(`sub_mem_corootSpan_of_isConjugatingIso`), and `cocharacterTransport_trans` compares the two
transports. Both choices map `s_T` to `D.s` (`IsQuasiSplitChoice.sT`). Every `t` with
`jH t = D.s` is trivial on the coroot span (`apply_corootSpan_eq_one`, from `IsDualGroupData`),
so the two transports of `s_T` agree on all cocharacters. Injectivity of the old embedding
(`IsDualSplitting.injective`) then gives `sT = c.sT`.

`deltaZero_splittingChange_eq_of_deltaIIITwo_eq` uses this. `Δ_I`, `Δ_III₁` depend on the
changed fields only through `s_T`, and `Δ_II`, `Δ_IV` do not depend on them. So the two values of
`deltaZero` are equal as soon as the two values of `deltaIIITwo` are.

## The cancellation for `Δ_III₂`

Write `cG`, `cH` for the matrix parts of the χ-data embeddings `ξ_T`, `ξ_{T_H}` of the old choices,
with cocycle `a` (`cH w = j(a w) · cG w`, `IsDeltaIIITwoCocycle`). Let `cG'`, `cH'` be χ-data
embeddings for the new Γ-splittings. Suppose `cG' = Int(k) ∘ cG` and `cH' = Int(kH) ∘ cH` for
elements `k`, `kH` of `Ĝ` with `j' = Int(k) ∘ j = Int(kH) ∘ j`. This is the form in which LS
(2.6.1), (2.6.2) state that the `Ĝ`-conjugacy class of `ξ_T` does not change.

* `exists_isDeltaIIITwoCocycle_of_conj`: `k⁻¹ kH` centralizes `j(T̂)`, so it equals `j(t₀)`
  (`IsDualSplitting.centralizer_le`). Since `cG(w)` acts on `j(T̂)` through the Galois action
  (`IsChiEmbedding.conj_torus`), the function `w ↦ a(w) · (w t₀⁻¹) t₀` is a cocycle for the new
  data in the sense of `IsDeltaIIITwoCocycle`.
* `deltaIIITwo_splittingChange_eq_of_conj`: `DeltaIIITwoChoiceValueEqStatement` makes both values
  of `deltaIIITwo` equal to the pairing with `γ` of these cocycles. A coboundary is a cocycle
  (`isDualCocycle_coboundary`), and `a` is a cocycle by hypothesis. The pairing is multiplicative
  on cocycles and trivial on coboundaries (`IsTorusPairing`), so the two values agree.

## The reduction

`deltaZeroSplittingChangeReduction` assumes `DeltaIIITwoChoiceValueEqStatement`,
`DeltaIIITwoChoiceCocycleClassStatement` and `DeltaIIITwoEmbeddingTransportStatement`. Of
`DeltaIIITwoChoiceCocycleClassStatement` only the first part is used: every `a` satisfying
`IsDeltaIIITwoCocycle` is a 1-cocycle.

The proof takes `a`, `cG`, `cH` from `IsQuasiSplitChoice.deltaIIITwo` for `c` and gets `k`, `cG'`
and `kH`, `cH'` from the transport statement. `kH` lies in `L.group` because `D.group ≤ L.group`
(`EndoscopicDatum.le`). The two results above then give the equality. This file does not prove
the three statements.
