# Changing `s_T`, the Borel subgroups and the Γ-splittings in `Δ_0` (reduction, Weil-type data)

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingChangeReduction`. It proves
`Weil.DeltaZeroSplittingChangeReductionStatement` of
`Langlands.Endoscopy.TransferFactor.WeilSplittingChange` (`Weil.deltaZeroSplittingChangeReduction`).

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §2.6 ((2.6.1), (2.6.2)), §3.1, §3.5 and the proof of Theorem 3.7.A.

## Setting

As in `Weil.DeltaZeroSplittingChangeStatement` (`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`):

* fixed data with `Weil.IsQuasiSplitTransferData`;
* a strongly regular `γ_G`;
* an admissible choice `c` for `(γ_H, γ_G)` (`IsQuasiSplitChoice`);
* an admissible new choice `c' = {c with sT, rootDatum, base, rootDatumH, baseH, dualTorus,
  rootHom, rootHomH}`.

The goal is `deltaZero … c = deltaZero … c'`.

## Conjugators (section `Conjugator`)

* `isSplittingChangeConjugator_of_conj` is the case of one base, LS (2.6.1) with `μ = 1`. Its
  hypotheses on `g ∈ GL_n` are:
  * `(g, 1) ∈ grp`;
  * `j' = Int g ∘ j`;
  * `x' i = Int g ∘ x i` for the simple indices `i` of `b`;
  * `g` commutes with `s(w)` for all `w`.

  Then `IsSplittingChangeConjugator grp P b b … g (fun _ => 1)` holds. For the Tits factor,
  `IsGaloisWeylTwist.conj` (`Langlands.Endoscopy.TransferFactor.SplittingConjugation`) shows that
  `g m g⁻¹` is a Tits representative for the new data. For the gauge, the same data
  `Λ, S, v₀, v₁` and `t = 1` work.
* `IsSplittingChangeConjugator.exists_chiEmbedding` is the transport of the χ-data embedding,
  LS (2.6.1), (2.6.2). Let `(h, gc)` be a conjugator from `(j, b, x, s)` to `(j', b', x', s)`, let
  the new data form a Γ-splitting (`IsDualSplitting grp P b' j' x' s`), and let `cG` be the matrix
  part of a χ-data embedding for the old data. Then there is `k` with `(k, 1) ∈ grp` and
  `j' = Int k ∘ j` such that `w ↦ k cG(w) k⁻¹` is the matrix part of a χ-data embedding for the
  new data. The proof applies `IsChiEmbedding.exists_conj_of_twistConj`
  (`Langlands.Endoscopy.TransferFactor.ChiEmbeddingTransport`), which gives `t ∈ T̂` with this
  property for `k = j'(t) · h`. Since `j'(t)` commutes with `j'(T̂)`, `Int k ∘ j = j'`.

## `s_T` and the other terms (section `Choice`)

* `Weil.sT_eq_of_isQuasiSplitChoice` (LS §3.1) proves `sT = c.sT`. The argument is that of
  `sT_eq_of_isQuasiSplitChoice` in `Langlands.Endoscopy.TransferFactor.SplittingChangeReduction`,
  for the fixed data of `Weil.IsQuasiSplitTransferData`:
  * `IsQuasiSplitChoice.dualTorus_eq` writes both embeddings `T̂ → Ĝ` through `jH` and
    conjugating isomorphisms `e_H`, `e_H'`;
  * these differ on each cocharacter by an element of the coroot span
    (`sub_mem_corootSpan_of_isConjugatingIso`, `cocharacterTransport_trans`);
  * every `t` with `jH t = D.s` is trivial on the coroot span (`apply_corootSpan_eq_one`, applied
    to the dual group data of the L-group splitting `IsLGroupSplitting D.group dH q jH xH sH` in
    the field `dualH` of `Weil.IsQuasiSplitTransferData`);
  * injectivity of `c.dualTorus` (`IsDualSplitting.injective`) gives the equality.
* `Weil.deltaZero_splittingChange_eq_of_deltaIIITwo_eq`: `Δ_I` and `Δ_III₁` depend on the changed
  fields only through `s_T`, and `Δ_II` and `Δ_IV` do not depend on them. So `deltaZero` is
  unchanged as soon as `deltaIIITwo` is.
* `Weil.deltaIIITwo_splittingChange_eq_of_conj` is the cancellation for `Δ_III₂` (LS (2.6.1),
  (2.6.2), §3.5). Let `cG`, `cH` be the matrix parts of the χ-data embeddings `ξ_T`, `ξ_{T_H}` of
  `c`, with cocycle `a` (`cH w = j(a w) · cG w`). Suppose they are carried to χ-data embeddings
  for the new Γ-splittings by `k`, `kH` with `j' = Int k ∘ j = Int kH ∘ j`. Then:
  * `exists_isDeltaIIITwoCocycle_of_conj` (`SplittingChangeReduction`) gives `t` such that
    `w ↦ a(w) · (w·t) t⁻¹` is a cocycle for the new data in the sense of `IsDeltaIIITwoCocycle`;
  * `Weil.DeltaIIITwoChoiceValueEqStatement` makes both values of `deltaIIITwo` equal to the
    pairing `pair c.torus` of these cocycles, evaluated at `Abelianization.of c.image`;
  * `a` is a 1-cocycle, and a coboundary is a cocycle (`isDualCocycle_coboundary`). The pairing
    is multiplicative on cocycles and trivial on coboundaries (`IsTorusPairing`), so the two
    values agree.

## The reduction

`Weil.deltaZeroSplittingChangeReduction` assumes three statements:
`Weil.DeltaIIITwoChoiceValueEqStatement`, `Weil.DeltaIIITwoChoiceCocycleClassStatement` and
`Weil.SplittingChangeConjugatorStatement`. It proceeds in four steps.

1. `exists_reindexed_choice` (`Langlands.Endoscopy.TransferFactor.ChoiceReindex`, using
   `IsConnectedReductive G` from `Weil.IsQuasiSplitTransferData.reductive`) replaces `c'` by an
   admissible choice `c''`. This `c''` has the root data `c.rootDatum`, `c.rootDatumH` of `c`, new
   bases `base₂`, `baseH₂` and new root homomorphisms `rootHom₂`, `rootHomH₂`, and the same
   `deltaZero` as `c'`. The relabelling of roots that it uses comes from the uniqueness of root
   data (`IsRootDatumOf`) and from `Langlands.Endoscopy.TransferFactor.ChiEmbeddingReindex`.
2. `Weil.SplittingChangeConjugatorStatement` for `c` and `c''` gives conjugators for `ᴸG` and
   for `𝓗`.
3. `IsQuasiSplitChoice.deltaIIITwo` for `c` gives `a`, `cG`, `cH`, and for `c''` it gives that the
   new data form Γ-splittings. The first part of `Weil.DeltaIIITwoChoiceCocycleClassStatement` says
   that `a` is a 1-cocycle; no other part is used. `IsSplittingChangeConjugator.exists_chiEmbedding`
   gives `k` and `kH`, and `kH` lies in `L.group` because `D.group ≤ L.group`
   (`EndoscopicDatum.le`).
4. `Weil.deltaIIITwo_splittingChange_eq_of_conj` and
   `Weil.deltaZero_splittingChange_eq_of_deltaIIITwo_eq` give `deltaZero … c = deltaZero … c''`.

This file does not prove the three assumed statements.
