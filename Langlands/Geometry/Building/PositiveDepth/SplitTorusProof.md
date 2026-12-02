# Positive-depth quotients of a split torus: proof

Module `Langlands.Geometry.Building.PositiveDepth.SplitTorusProof`, namespace
`Langlands.Geometry.Building`, at an arbitrary universe `u`. The theorem
`splitTorusPositiveDepth : SplitTorusPositiveDepthStatement` proves the statement of
[`SplitTorusStatement`](SplitTorusStatement.md): for the split torus `T = 𝔾ₘ^I` over a
nonarchimedean local field `F` with residue field of order `q`, `d = |I|`, and
`P = ParahoricBuildingData.ofTorus T _`, the cardinalities of the quotients `P_{x,r}/P_{x,s}` and
`P_{x,r}/P_{x,r+}`, the weakly induced torus clause, and the checks of the alternatives of KP
§13.5 at `(3/2, 3)` and `(2, 4)`.

## Auxiliary results of this module

Throughout, `T` is `splitTorus.commGroupScheme (Spec F) I`, `P` its parahoric-building data,
`x` a point of the apartment and `r, s : ℝ≥0`.

- `isTamelyRamifiedOverUnramifiedClosure_bot`: the intermediate field `⊥` of `F^sep/K`, which is
  `K = F^ur` itself, is tamely ramified over `K` in the sense of
  `IsTamelyRamifiedOverUnramifiedClosure`, with exponent `e = 1`.
- `isWeaklyInducedTorus_of_isSplitTorus`: a split torus over `K` is weakly induced (KP Definition
  B.6.2), with `L = K`.
- `positiveDepthGroup_splitTorus`: `P_{x,r} = T(F)_r`, the minimal congruent subgroup
  `minimalCongruentBasePoints F T hS r`.
- `card_positiveDepthQuotient_splitTorus`: for `0 < r ≤ s`, `P_{x,r}/P_{x,s}` has
  `q^((⌈s⌉ - ⌈r⌉)·d)` elements.
- `positiveDepthGroupPlus_splitTorus`: `P_{x,r+} = P_{x,⌊r⌋+1}`.
- `card_positiveDepthGraded_splitTorus`: for `r > 0`, `P_{x,r}/P_{x,r+}` has
  `q^((⌊r⌋ + 1 - ⌈r⌉)·d)` elements.
- `hasWeaklyInducedMaximallySplitTorus_splitTorus`: `HasWeaklyInducedMaximallySplitTorus F T`.

Here `⌈·⌉₊` and `⌊·⌋₊` are the natural ceiling and floor of the real number `r`.

## Proof

**Tameness of `K` over itself.** `isTamelyRamifiedOverUnramifiedClosure_bot` takes `e = 1`. The
characteristic of the residue field `𝓀[F]` does not divide `1`, because the characteristic of a
nontrivial ring is not `1` (`CharP.ringChar_ne_one`). Every element of `⊥` is the image of some
`y ∈ K`, and the valuation of `y` is the valuation of an element `a ∈ F`
(`LocalGalois.Separable.fixedFieldValuesFromBase`, `LocalGalois.Separable.fixedFieldValuation_base`).
For a split torus `S` over `K`, `isWeaklyInducedTorus_of_isSplitTorus` takes `L = ⊥`. That field
is finite over `K`, tame by the previous lemma, and the scalar extension of `S` to it is split,
hence induced (`GeneralLinearParahoric.isInducedTorus_of_isSplitTorus`).

**`P_{x,r}` is `T(F)_r`.** By definition (`positiveDepthGroup`, KP Definition 13.2.1), `P_{x,r}`
is the image of the centralizer group `P.minimalCongruentCentralizerPoints r` under the inclusion
of the centralizer `Z`, joined with the root-group filtration `sharpFiltration` at `x`. A
commutative group has no relative roots (`ValuationBuildingData.relativeRoots_eq_empty_of_commutative`),
so the root-group part is a supremum over an empty index type, hence `⊥`. The inclusion of `Z` is
the identity of `T`, and since `Z = T` is a torus,
`minimalCongruentCentralizerPoints_eq_basePoints` identifies the centralizer group with
`minimalCongruentBasePoints F T hS r`. This is `positiveDepthGroup_splitTorus`; it holds for every
`r`, including `r = 0`.

**Clause 1.** The cardinality of the coset type `A ⧸ B.subgroupOf A` is, by definition, the
relative index `B.relIndex A`. `card_positiveDepthQuotient_splitTorus` rewrites both groups with
`positiveDepthGroup_splitTorus` and applies `relIndex_minimalCongruentBasePoints_splitTorus`
(`SplitTorusCoordinates`), which computes `[T(F)_r : T(F)_s] = q^((⌈s⌉ - ⌈r⌉)·d)` from
`T(F)_r = (1 + 𝔪^⌈r⌉)^I` and `[1 + 𝔪^a : 1 + 𝔪^b] = q^(b-a)` (`FML.relIndex_unitFiltration`,
`Langlands.LocalField.UnitFiltrationIndex`).

**`P_{x,r+}`.** `P_{x,r+}` is the supremum of `P_{x,s}` over `s > r`. Put `n₀ = ⌊r⌋ + 1`, a
natural number with `r < n₀`; so `P_{x,n₀} ≤ P_{x,r+}`. Conversely, for `s > r`, `⌊r⌋ ≤ r < s ≤ ⌈s⌉`
gives `n₀ ≤ ⌈s⌉`. In the coordinates of `minimalCongruentBasePoints_splitTorus_eq_comap`,
`P_{x,s} = (1 + 𝔪^⌈s⌉)^I` and `P_{x,n₀} = (1 + 𝔪^n₀)^I`, using `⌈n₀⌉ = n₀`, so
`P_{x,s} ≤ P_{x,n₀}` follows coordinatewise from `FML.unitFiltration_le_of_le`. This is
`positiveDepthGroupPlus_splitTorus`. Then `card_positiveDepthGraded_splitTorus` is clause 1 for
the pair `r ≤ n₀`, with exponent `(n₀ - ⌈r⌉)·d`.

**Clause 2.** For a positive integer `n`, `⌊n⌋ = ⌈n⌉ = n`, so the exponent
`(⌊n⌋ + 1 - ⌈n⌉)·d` is `1·d = d`.

**Clause 3.** For `r > 0` not an integer, `⌊r⌋ < ⌈r⌉`: otherwise `r ≤ ⌈r⌉ ≤ ⌊r⌋ ≤ r` would make
`r = ⌊r⌋` an integer. With `⌈r⌉ ≤ ⌊r⌋ + 1` (`Nat.ceil_le_floor_add_one`), `⌈r⌉ = ⌊r⌋ + 1`, the
exponent is `0`, and the quotient has `q^0 = 1` element.

**Clause 4.** `hasWeaklyInducedMaximallySplitTorus_splitTorus` takes the scalar extension of the
centralizer `Z = T` to `K`. It is a maximally split maximal torus of `T_K`
(`ParahoricBuildingData.isMaximallySplitMaximalTorus_centralizer_baseChange`), and it is split,
being the scalar extension of the split torus `T` (`IsSplitTorus.baseChange`), hence weakly induced
by `isWeaklyInducedTorus_of_isSplitTorus`.

**The pair `(3/2, 3)`.** `3 ≤ 2·(3/2)` holds in `ℝ≥0` by `norm_num`. Alternative (2) fails:
suppose `r₀ < 1`, `n > 0`, `3/2 = r₀ + n` and `3 ≤ r₀ + 2n`. In `ℝ`, the last two give `n ≥ 3/2`,
so `1 < n` and `n ≥ 2` as natural numbers; then `r₀ = 3/2 - n < 0`, contradicting `r₀ ≥ 0`
(`linarith`). Alternative (3) fails because `2·(3/2) ≤ 3/2 + 1` would say `3 ≤ 5/2`
(`norm_num`). The cardinality is clause 1 for `3/2 ≤ 3`, with `⌈3⌉ = 3` and `⌈3/2⌉ = 2`
(`Nat.ceil_eq_iff`), so the exponent is `(3 - 2)·d = d`.

**The pair `(2, 4)`.** `4 ≤ 2·2` by `norm_num`; alternative (2) holds with `r₀ = 0` and `n = 2`,
since `2 = 0 + 2` and `4 ≤ 0 + 2·2`. The cardinality is clause 1 for `2 ≤ 4`, with `⌈4⌉ = 4` and
`⌈2⌉ = 2`, so the exponent is `(4 - 2)·d = 2·d`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`: §13.5 and Theorem 13.5.1 (printed pp. 474–476,
PDF pp. 505–507), Definition 13.2.1 for `P_{x,r}`, Definition B.6.2 for weakly induced tori, and
Corollary B.10.13 (printed p. 692, PDF p. 723) for the minimal congruent filtration of induced
tori. The statement and its sources are described in [`SplitTorusStatement`](SplitTorusStatement.md).
