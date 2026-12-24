# Bruhat factors fixed by pinned automorphisms

The module `Langlands.Endoscopy.Cover.PinnedFixedBruhat` works with a split pinning `p` of a
group scheme `G` over a field `k` and with pinned automorphisms `θ : p.Iso p`. Its main result,
`SplitPinning.exists_fixed_mul_torusPoint_mul`, is the following. Let `k` be infinite, `A` a set of
pinned automorphisms, and `y` a rational point of `G` such that `y⁻¹ θ(y)` is central in the
rational points for every `θ ∈ A`. Then `y = x · t · u`, where `t` is a rational point of the pinned
torus, `x` and `u` are fixed by every `θ ∈ A`, and `t⁻¹ θ(t)` is central for every `θ ∈ A`.

This is the Bruhat-decomposition step in the proof of Kottwitz, *Stable trace formula: cuspidal
tempered terms*, Duke Math. J. 51 (1984), Lemma 1.6 (p. 615). The proof uses the Bruhat
decomposition for the Borel subgroup attached to the cocharacter `2ρ^∨`, with the pinned Weyl
representatives (reduced-word products of the pinned lifts of simple reflections) as
representatives of the Weyl group. A pinned automorphism fixes `2ρ^∨`, so it preserves this
Borel subgroup and its unipotent radical, and the factors in the decomposition can be compared
directly.

Throughout, `map θ` stands for `rationalPoints.map θ.groupIso.hom`. The Borel subgroup,
its unipotent radical and the opposite unipotent radical are `RationalPoint.parabolic χ`,
`RationalPoint.unipotent χ` and `RationalPoint.unipotent (Dynamic.oppositeCocharacter χ)` for
`χ = p.positiveCorootGm`.

## Declarations

### Pinned Weyl representatives under pinned automorphisms

- `SplitPinning.Iso.titsNormalizerPoint_map`: `map θ` carries the pinned lift
  `p.titsNormalizerPoint a` of the simple reflection `s_a` to `p.titsNormalizerPoint (θ.simpleIndex a)`.
  The lift is the product of the unit point and the opposite factor pair of the normalized simple
  root parametrization; `θ` transports root subgroups (`RelativeRoot.comp_mem_subgroup_of_transport`)
  and normalizer points (`mem_normalizerPoints_transport_iff`), so the image is an opposite factor
  pair for `θ a`, which is unique (`eq_oppositeFactorPair`).
- `SplitPinning.Iso.wordPerm_map_simpleIndex`: the permutation of a word with letters moved by
  `θ.simpleIndex` is the conjugate of the permutation of the word by `θ.indexEquiv`. This is
  induction on the word, using that `θ.indexEquiv` conjugates the reflection of `a` to the
  reflection of `θ a`.
- `SplitPinning.Iso.pinnedWeylRepresentative_map`: if `θ.indexEquiv` commutes with a Weyl
  permutation `w`, then `map θ` fixes the pinned Weyl representative `ṅ_w`. The image of `ṅ_w`
  is the product along the moved reduced word, which is again a reduced word for `w`; the pinned
  lifts satisfy the braid relations, so `braidSection_eq` gives the same product.
- `SplitPinning.Iso.map_pinnedWeylRepresentative`: for every `w`, `map θ ṅ_w` is the product of
  the pinned lifts along the reduced word of `w` with letters moved by `θ.simpleIndex`.

### An invariant generic cocharacter

- `SplitPinning.positiveCorootSum`: the sum `2ρ^∨` of the positive coroots.
  `latticePairing_positiveCorootSum` computes its pairing with a root as twice the height, and
  `isGenericCocharacter_positiveCorootSum` concludes that `2ρ^∨` pairs nontrivially with every
  root.
- `SplitPinning.Iso.positiveCorootSum_congr`: `θ` fixes `2ρ^∨`, because it permutes the positive
  coroots.
- `SplitPinning.positiveCorootGm`: the cocharacter `2ρ^∨ : 𝔾_m → G`;
  `SplitPinning.Iso.positiveCorootGm_comp` states `p.positiveCorootGm ≫ θ.groupIso.hom = p.positiveCorootGm`.
- `SplitPinning.map_mem_parabolic_of_comp`, `map_mem_unipotent_of_comp`, `map_mem_levi_of_comp`:
  an automorphism `e` of `G` fixing a cocharacter `χ` preserves the rational points of the
  parabolic, unipotent and Levi subgroups of `χ` (from `Dynamic.parabolic_eq_comap_of_iso` and its
  analogues). `oppositeCocharacter_comp` states that `e` then fixes the opposite cocharacter too.
- `SplitPinning.levi_positiveCorootGm`, `SplitPinning.centralizerPoints_eq_range`: the rational
  Levi points of `2ρ^∨` and the rational points centralizing the pinned torus are both the
  rational points of the pinned torus (`genericCentralizer`, `maximalTorusCentralizer`).
  `centralizerPoints_le_normalizerPoints` is the evident inclusion.

### The permutation of the roots induced by a normalizer point

- `SplitPinning.normalizerRootIndexPerm`: the homomorphism from the normalizer points of the
  pinned torus to permutations of the root indices, through the relative Weyl group.
  `root_normalizerRootIndexPerm` identifies it with the Weyl action on roots.
- `SplitPinning.inv_mul_mem_centralizerPoints`: two normalizer points with the same permutation
  differ by a point centralizing the torus (injectivity of the relative Weyl group action on
  roots).
- `normalizerRootIndexPerm_pinnedWeylRepresentative`, `normalizerRootIndexPerm_titsNormalizerPoint`,
  `normalizerRootIndexPerm_list_prod`: the permutation of `ṅ_w` is `w`, that of the lift of `s_a`
  is the simple reflection, and that of a product of lifts is the permutation of the word.
- `reflectionPerm_mem_weylPerms`, `indexEquiv_mem_weylPerms`, `exists_normalizerRootIndexPerm_eq`:
  every reflection, every Weyl group element, and hence the permutation of every normalizer point
  lies in the group generated by the simple reflections.

### The Bruhat decomposition with pinned Weyl representatives

- `SplitPinning.exists_eq_mul_pinnedWeylRepresentative_mul`: every rational point is
  `y = a ṅ_w q` with `a` in the unipotent radical, `ṅ_w⁻¹ a ṅ_w` in the opposite unipotent
  radical, and `q` in the Borel subgroup. The rational Bruhat decomposition (`rationalBruhat`)
  gives `y = p₁ n p₂`; `p₁` is a unipotent point times a torus point
  (`RationalPoint.existsUnique_unipotent_mul_levi`), the torus point is absorbed into `n`, `n` is
  replaced by `ṅ_w` for the Weyl permutation of `n` (at the cost of a torus point on the right),
  and the unipotent factor is split along `ṅ_w`
  (`hasUnipotentWeylFactorization_of_oppositeCell`).
- `SplitPinning.eq_of_mul_mul_eq`: uniqueness of `a` and `q` in `a m q` when `m⁻¹ a m` lies in
  the opposite unipotent radical, since that radical meets the Borel subgroup trivially
  (`Dynamic.opposite_unipotent_inf_parabolic`).

### Points fixed modulo the centre

- `SplitPinning.mem_centralizerPoints_of_commute`: over an infinite field, a rational point
  commuting with every rational point centralizes the pinned torus (`normalizerPointsInfiniteField`).
- `SplitPinning.mem_levi_of_mem_centralizerPoints`: such a point is a Levi point of `2ρ^∨`.
- `SplitPinning.Iso.map_eq_of_eq_mul_pinnedWeylRepresentative_mul`: if `y = a ṅ_w q` is as above
  and `z = y⁻¹ θ(y)` is central, then `θ(a) = a`, `θ(ṅ_w) = ṅ_w` and `θ(q) = q z`.
- `SplitPinning.exists_fixed_mul_torusPoint_mul`: the main result stated above.

## Proof of `Iso.map_eq_of_eq_mul_pinnedWeylRepresentative_mul`

The central point `z` centralizes the torus, so it lies in the Borel subgroup. Then
`θ(y) = y z = a ṅ_w (q z)`, and also `θ(y) = θ(a) θ(ṅ_w) θ(q)` with `θ(a)` in the unipotent
radical and `θ(q)` in the Borel subgroup. Hence `θ(ṅ_w) = θ(a)⁻¹ a · ṅ_w · q z θ(q)⁻¹` lies in the
double coset of `ṅ_w`. By `map_pinnedWeylRepresentative`, `θ(ṅ_w)` is a normalizer point. The
uniqueness part of the rational Bruhat decomposition then gives it the same relative Weyl class
as `ṅ_w`, so the two have the same permutation of the roots. Computing the permutations with
`normalizerRootIndexPerm_list_prod`, `wordPerm_map_simpleIndex` and `wordPerm_reducedWord` gives
`θ.indexEquiv · w · θ.indexEquiv⁻¹ = w`, and `pinnedWeylRepresentative_map` gives `θ(ṅ_w) = ṅ_w`.
Now `ṅ_w⁻¹ θ(a) ṅ_w = θ(ṅ_w⁻¹ a ṅ_w)` lies in the opposite unipotent radical, so
`eq_of_mul_mul_eq` applied to `θ(a) ṅ_w θ(q) = a ṅ_w (q z)` gives `θ(a) = a` and `θ(q) = q z`.

## Proof of `exists_fixed_mul_torusPoint_mul`

Write `y = a ṅ_w q` by `exists_eq_mul_pinnedWeylRepresentative_mul` and `q = l u` with `l` a
Levi point and `u` unipotent (`RationalPoint.existsUnique_levi_mul_unipotent`). By
`levi_positiveCorootGm`, `l` is the image of a rational torus point `t`. Take `x = a ṅ_w`. For
`θ ∈ A` with `z = y⁻¹ θ(y)`, the previous result gives `θ(x) = x` and `θ(q) = q z`. Both
`(θ(l), θ(u))` and `(l z, u)` are Levi-times-unipotent factorizations of `q z`; for the second,
`z` commutes with `u` and `l z` is a Levi point. By uniqueness, `θ(u) = u` and `θ(l) = l z`, so
`l⁻¹ θ(l) = z` is central.
