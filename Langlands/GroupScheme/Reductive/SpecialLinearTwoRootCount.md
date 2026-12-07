# The two roots of `SL₂`

The module `Langlands.GroupScheme.Reductive.SpecialLinearTwoRootCount` proves that every split
pinning of `SL₂` over a field has exactly two roots. Here `SL₂` is
`SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)`.

## Results

- `Langlands.GroupScheme.SpecialLinear.lieDimension_fin_two (k)`: the Lie algebra of `SL₂` over a
  field `k` has dimension `3`, that is,
  `Lie.dimension (groupScheme (Fin 2) (CommRingCat.of k)) = 3`.
- `Langlands.GroupScheme.SpecialLinear.card_rootIndex_fin_two (p)`: for every field `k` and
  every split pinning `p : SplitPinning (groupScheme (Fin 2) (CommRingCat.of k))`,
  `Nat.card p.rootIndex = 2`.

## Proofs

**Lie dimension.** `lieDimension_fin_two` is the case `n = Fin 2` of
`SpecialLinear.lieDimension_groupScheme` (module
`Langlands.Geometry.Building.SU3Regression.LieDimension`), which gives the dimension
`#n ^ 2 - 1` of the Lie algebra of `SL_n`. With `Fintype.card_fin` this is `2 ^ 2 - 1 = 3`.

**Two roots.** Let `p` be a split pinning of `SL₂`, with split maximal torus `T`. Write
`N = Nat.card p.rootIndex` for the number of roots and `r` for the dimension of the Lie algebra
of `T`. The proof combines three Library results.

1. `IsRootDatumOf.finrank_lie_eq_torus_add_card` (module
   `Langlands.GroupScheme.Reductive.IsogenyRootIndex`), applied to the root datum of `p`, the
   connected reductive structure of `SL₂` and the split maximal torus of `p`, gives the root
   space decomposition of dimensions: `dim Lie(SL₂) = r + N`. By `lieDimension_fin_two` this is
   `3 = r + N`.
2. `SplitPinning.torusDimension_eq_card_base_of_isSimplyConnected` (module
   `Langlands.GroupScheme.Rational.TypeD5ClosedSubgroupRank`), applied with
   `SpecialLinear.isSimplyConnected (Fin 2) k`, gives `r = Nat.card p.base.support`, the number
   of simple roots.
3. The simple roots are among the roots, so `r ≤ N` (`Finite.card_subtype_le`). If there is a
   root, the base has a simple root (`RootPairing.Base.support_nonempty`), so `N > 0` implies
   `r > 0`.

From `3 = r + N`, `r ≤ N` and `N > 0 → r > 0` the arithmetic (`omega`) leaves only `r = 1` and
`N = 2`: `N = 0` would force `r = 3 > N`, and `N = 1` would force `r = 2 > N`.

## Mathematical origin

This is the familiar fact that `SL₂` has rank one and the two roots `±α`, read off from the
decomposition `𝔰𝔩₂ = 𝔱 ⊕ 𝔤_α ⊕ 𝔤_{−α}` of its three-dimensional Lie algebra. Brylinski and
Deligne use it at the start of their construction for groups isomorphic to `SL(2)`, with the
two roots `α₊` and `α₋` of the root subgroups `U₊` and `U₋`: J.-L. Brylinski and P. Deligne,
*Central extensions of reductive groups by K₂*, Publ. Math. IHÉS 94 (2001), §11.1, printed
pp. 72–73 (PDF pp. 68–69). The proof here does not follow a printed argument; it derives the
count from the Library's dimension formula for split reductive groups as explained above.
