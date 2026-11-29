# Residue-characteristic powers in the minimal congruent torus filtration: proof

`minimalCongruentResiduePower` proves
`Langlands.Geometry.Building.MinimalCongruentResiduePowerStatement` from
`TorusFiltration.ResiduePowerStatement`. Let `F` be a nonarchimedean local field of
either characteristic, `K = inertiaFixedField F`, `O = fixedFieldIntegers F` and
`p = ringChar (IsLocalRing.ResidueField O)`. For every `K`-torus `T` and depths
`0 < r ≤ s` with `s ≤ 2 r` and `s ≤ r + 1`, the theorem shows that `g ^ p` lies in
`minimalCongruentPoints F T hT s` for every `g` in `minimalCongruentPoints F T hT r`.
The filtration is the Library's construction in `TorusFiltration.Points`, and no
hypothesis is added. The proof splits into the cases `r ≥ 1` and `r < 1`. Both
cases hold in either characteristic of `F`: the only fact about `p` they use is
that `p` lies in the maximal ideal of `O`. In positive characteristic the image of
`p` in a field of characteristic `p` is zero.

The proof uses the following unit, character and induced-torus estimates.

## The unit estimate

`pow_mem_addValuationUnitFiltration` works over any field `L` with a real additive
valuation `ω : AddValuation L (WithTop ℝ)`. It assumes `1 ≤ ω p`, `s ≤ 2 r` and
`s ≤ r + 1`. It shows that the `p`th power maps `addValuationUnitFiltration ω r`,
the units `x` with `ω x = 0` and `ω (x − 1) ≥ r`, into
`addValuationUnitFiltration ω s`.

The private lemma `exists_one_add_pow` shows that for `ω y ≥ 0` and every natural
number `n` there is an integral `z` (one with `ω z ≥ 0`) such that

    (1 + y) ^ n = 1 + n y + y ^ 2 z.

The proof is induction on `n`. It starts at `z = 0` and passes from exponent `n` to
`n + 1` by `z ↦ n + (1 + y) z`, since

    (1 + n y + y ^ 2 z)(1 + y) = 1 + (n + 1) y + y ^ 2 (n + (1 + y) z).

Here `ω n ≥ 0` (the private `natCast_nonneg`) and `ω (1 + y) ≥ 0`, so the new
coefficient is integral. Put `y = x − 1`. Then `x ^ p − 1 = p y + y ^ 2 z`, where

* `ω (p y) = ω p + ω y ≥ 1 + r ≥ s`, and
* `ω (y ^ 2 z) = 2 ω y + ω z ≥ 2 r ≥ s`.

The ultrametric inequality gives `ω (x ^ p − 1) ≥ s`. Also
`ω (x ^ p) = p · ω x = 0`. When `p = 0` in `L` the first term vanishes and the
estimate still holds.

`pow_mem_extendedCharacterCongruence` lifts this estimate to the subgroups
`extendedCharacterCongruence k L ω G r` of an arbitrary group scheme `G` over a
field `k`, with `L` a `k`-algebra. These consist of the rational points whose
images in `G(L)` have every character value in `addValuationUnitFiltration ω r`.
Characters are homomorphisms, so `χ (g ^ p) = χ (g) ^ p`, and the unit estimate
applies to each character value. This step does not use that `G` is a torus or
that it is induced.

## The valuation of the residue characteristic

`one_le_algebraicExtensionAddValuation_residueChar` shows that the image of `p` in
the separable closure `SeparableClosure F` has
`algebraicExtensionAddValuation F (SeparableClosure F)` valuation at least `1`.
On `F` this valuation agrees with the normalized order `FML.ord F`
(`algebraicExtensionAddValuation_base_of_ord_eq`), and
`localGeometricCharacterCongruence` is defined with it. The proof runs as
follows:

1. `IntegralModel.residueChar_mem_maximalIdeal` puts `p` in the maximal ideal of
   `O`.
2. `integerToFixedField F` is a ring homomorphism from the integers of `F` to `O`.
   If `p` were a unit of `FML.ringOfIntegers F`, its image `p` would be a unit of
   `O`. Hence `p` lies in the maximal ideal of `FML.ringOfIntegers F`, and
   `FML.mem_maximalIdeal_iff_ord_pos` gives `0 < FML.ord F p`.
3. If `FML.ord F p = ⊤`, then `p = 0` in `F` (`FML.ord_eq_top_iff`), so its image
   in the separable closure has infinite valuation. This is the case where `F` has
   positive characteristic.
4. Otherwise `FML.ord F p = n` with `n` a positive integer, and
   `algebraicExtensionAddValuation_base_of_ord_eq` gives the valuation `n ≥ 1` for
   the image of `p`.

## Induced tori

`minimalCongruentPoints_eq_localTorusFiltration_of_induced` proves that on an
induced `K`-torus `S`, the minimal congruent filtration equals the standard
filtration `localTorusFiltration` at every depth. This is the induced case of
Corollary B.10.13. The Library also proves this equality for weakly induced tori
as `minimalCongruentWeaklyInduced`, whose hypothesis is
`IsWeaklyInducedTorus`. `WeaklyInducedProof` proves the induced case directly from
`IsInducedTorus`. The proof is induction over `exists_depthParts`:

* At depth zero both sides are the integral points of the connected Néron model
  (`connectedNeronModel_integralPoints`).
* At shallow positive depth `q`, `minimalCongruentShallowSubgroup` is the
  supremum of the first congruence subgroup of the connected Néron model and the
  induced images `inducedTorusStandardImages`. The first subgroup lies in the
  standard depth-one term by `inducedStandardCongruence` at depth `0`, and hence
  in the depth-`q` term because the standard filtration is antitone
  (`localTorusFiltration_antitone`). The second lies in the standard term by
  `inducedImages_le_standard_at_positiveDepth`. Conversely,
  `localTorusFiltration_eq_geometric_of_induced` identifies the standard term
  with `localGeometricCharacterCongruence F S q`. The identity homomorphism of
  `S` exhibits that subgroup as one of the induced images.
* From depth `d` to `d + 1`, with `M = minimalCongruentModel F S hT d`, both
  `minimalCongruentCongruence` and `inducedStandardCongruence` identify the
  depth-`d + 1` term with the first congruence subgroup of `M`.

## Depth at least one

Let `r ≥ 1`. `exists_depthParts` writes `r = q + n` with `0 ≤ q < 1` and
`n > 0` a natural number. The model `M = minimalCongruentModel F T hT q` is a
smooth model whose integral points are `minimalCongruentShallowSubgroup F T hT q`.
`minimalCongruentPoints_add_pnat` for `n` and for `n + 1` on this model identifies
`T(K)_r` with `M.congruenceSubgroupAt n` and `T(K)_{r+1}` with
`M.congruenceSubgroupAt (n + 1)`.
`IntegralModel.pow_mem_congruenceSubgroupAt_succ` applies to `p`, which lies in the
maximal ideal of `O`, and sends `g` from level `n` to `g ^ p` at level `n + 1`.
Thus `g ^ p ∈ T(K)_{r+1}`. Since `s ≤ r + 1`, `minimalCongruentPoints_antitone`
gives `g ^ p ∈ T(K)_s`.

## Depth below one

Let `0 < r < 1`. `T(K)` is commutative (the commutative monoid object structure
`T.comm`), so `x ↦ x ^ p` is a homomorphism. The elements `x` with
`x ^ p ∈ T(K)_s` therefore form a subgroup `H`. `minimalCongruentPoints_of_lt_one`
identifies `T(K)_r` with `minimalCongruentShallowSubgroup F T hT r`. Since
`r ≠ 0`, that subgroup is the supremum of two subgroups, and the proof shows
that each lies in `H`.

* The first congruence subgroup of `connectedNeronModel F T hT`, which is its
  level-one congruence subgroup (`IntegralModel.congruenceSubgroupAt_one`). The
  congruence power lemma sends it to level two, which is `T(K)_2` by
  `minimalCongruentPoints_pnat`. Since `s ≤ r + 1 ≤ 2`, antitonicity gives
  `T(K)_2 ≤ T(K)_s`.
* The images `inducedTorusStandardImages F T r`. Let `f : S → T` be a
  homomorphism from an induced torus `S` and `t ∈ localGeometricCharacterCongruence F S r`.
  Then `localGeometricCharacterCongruence` is `extendedCharacterCongruence` for
  the separable closure with `algebraicExtensionAddValuation`. The character
  estimate and the bound on the valuation of `p` give
  `t ^ p ∈ localGeometricCharacterCongruence F S s`. Since `s > 0`,
  `localTorusFiltration_eq_geometric_of_induced` identifies this subgroup with the
  standard term at `s`. The induced comparison above identifies the standard term
  with `minimalCongruentPoints F S _ s`. Finally `minimalCongruentFunctoriality`
  gives `f(t) ^ p = f(t ^ p) ∈ T(K)_s`.

Hence `T(K)_r ≤ H`, which is the claim.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023)
(`kaletha-prasad-2023-bruhat-tits-new-approach`):

* Definition B.10.8 and Proposition B.10.10 (printed p. 690 / PDF p. 721): the
  construction, functoriality and congruence property of the minimal congruent
  filtration.
* Corollary B.10.13 (printed p. 692 / PDF p. 723): the comparison with the
  standard filtration on induced tori.
* Proposition A.5.19 (printed pp. 641–643 / PDF pp. 672–674): the congruence
  power estimate.

The corrections of 1 November 2024 (`kaletha-prasad-2024-corrections`, PDF p. 50)
specify that the generating tori in B.10.8(2) are induced. The target module's
Markdown explains the restriction of the range of B.10.17 (printed p. 695) to
`s ≤ min (2 r, r + 1)` and gives examples showing that both bounds are needed.
