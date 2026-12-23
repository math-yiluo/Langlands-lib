# Proof of the pinned Tits product

Module `Langlands.Endoscopy.Cover.PinnedTitsProductProof`. The theorem
`Langlands.Endoscopy.Cover.pinnedTitsProduct` proves
`Langlands.Endoscopy.Cover.PinnedTitsProductStatement` (see
[the statement](PinnedTitsProduct.md) for its sources: Langlands–Shelstad, *On the definition of
transfer factors*, §2.1, Lemma 2.1.A and §2.6; Kaletha, *On L-embeddings and double covers of
tori over local fields*, (4.1.1)).

## Route

The Galois group `Gal(K/F)` acts on the split root pairing `P` by automorphisms,
`δ = IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP`, whose coweight
map at `σ` is the action `torusAction F K T σ⁻¹` on cocharacters, whose weight map is the
action on characters and whose index map is the Galois action on root indices. The closed
immersion `hcl` of `T_K` into `G_K` is the base change of the closed immersion of the maximal
torus (`IsClosedSubgroup.baseChange`).

A pinned realization `hR : IsPinnedRealization P b q L j x s` then gives
`H : TransferFactor.DualTits.TwistData L.group P b (torusAction F K T) δ q j x s` from
`hR.splitting`, the two clauses of `hR.simple`, the coweight map of `δ` (by `rfl`) and
`hR.stable` (`weylOnDual` and `dualAct` unfold to the forms used there). The four parts of
`PinnedProductLaw` follow from the results of
`Langlands.Endoscopy.TransferFactor.DualTitsTwist` and
`Langlands.Endoscopy.TransferFactor.DualTitsCocycle`:

1. **Representatives over all reduced words**: `existsUnique_isDualTitsElement H.lifts`.
2. **The unique pinned lift**: `H.existsUnique_isGaloisWeylTwist`. Any pinned lift `a`
   equals `H.lift` (`H.eq_of_isGaloisWeylTwist`), so the remaining claims are about `H.lift`.
3. **Local constancy.** `H.lift w` depends only on `s w` and `q w` (`H.lift_eq_of`). For
   `w₀ ∈ W`, the set `{w | s w = s w₀} ∩ q⁻¹{q w₀}` is an open neighbourhood of `w₀` on which
   `H.lift` is constant: the first set is open because `s` is locally constant, the second
   because `q` is continuous into the finite discrete group `Gal(K/F)`. This is the criterion
   `IsLocallyConstant.iff_exists_open`. Membership in `L.group` is `H.lift_mem`.
4. **The product.** `H.lift_mul_lift` and `H.titsSign_eq` give
   `(a(u) s(u)) (a(v) s(v)) = j(t) a(uv) s(uv)` with `t` the product of `(-1) ⊗ α_β` over the
   indices `β` of `P` with `β > 0`, `δ(q(u))⁻¹ β < 0`, `δ(q(u) q(v))⁻¹ β > 0`. The theorem
   `titsValue_ofRoots` identifies this product with
   `(CoverDatum.ofRoots hG hi hT).titsValue p (q u, q v)` for a base gauge `p`.

## Comparison with the cover datum of the roots

The section `Roots` of the module proves the comparison used in step 4.

- `IsSplitPairingOf.range_root`, `rootSet_finite`, `root_mem`: the roots `P.root β` are the
  roots of `T_K` in `G_K` (second clause of `IsSplitPairingOf`); in particular they lie in
  `rootFinset K i`.
- `IsSplitPairingOf.rootIndex` sends `β` to `P.root β` as an index of the cover datum, and
  `rootIndex_bijective` shows this is a bijection, by injectivity of `P.root` and the equality
  of the two root sets.
- `basePositive_root_iff`: `basePositive P b (P.root β) ↔ b.IsPos β`. By definition
  `basePositive` asks for an index with root `P.root β` whose coroot is a sum of simple
  coroots; by injectivity of `P.root` this is the coroot of `β`, and
  `Langlands.Group.RootBase.isPos_iff_coroot_mem_closure` applies (both lattices are
  reflexive because `P.toLinearMap` is a perfect pairing).
- `ofRoots_act_rootIndex`: the Galois action of `CoverDatum.ofRoots` on `rootIndex β` is
  `rootIndex` of the Galois action of `δ σ` on `β`, by
  `RootPairing.Hom.root_weightMap_apply` and the weight map of `δ`.
- `titsValue_ofRoots`: reindexing `CoverDatum.titsValue` along `rootIndex`
  (`Finset.prod_bijective`), the three positivity conditions match by `IsBaseGauge`,
  `basePositive_root_iff` and `ofRoots_act_rootIndex`, and the factors match because the
  label sign of `CoverDatum.ofRoots` at `a` is `tensorPoint (latticePairing _) (-1) a` and
  `P.toLinearMap = latticePairing _` (first clause of `IsSplitPairingOf`).
