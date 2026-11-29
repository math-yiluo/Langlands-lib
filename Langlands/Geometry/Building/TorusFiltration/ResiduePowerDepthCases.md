# Residue-characteristic powers in the minimal congruent torus filtration

The module proves `Langlands.Geometry.Building.MinimalCongruentResiduePowerStatement`
as `Langlands.Geometry.Building.minimalCongruentResiduePower_byDepth`. Let `F` be a
nonarchimedean local field, `K = inertiaFixedField F`, `O = fixedFieldIntegers F`
and `p = ringChar (IsLocalRing.ResidueField O)`. For every `K`-torus `T` and
all `r s : ℝ≥0` with `0 < r ≤ s`, `s ≤ 2 * r` and `s ≤ r + 1`, the theorem
says that `g ^ p ∈ minimalCongruentPoints F T hT s` for every
`g ∈ minimalCongruentPoints F T hT r`. The proof splits into the cases
`r ≥ 1` and `0 < r < 1`. It also proves four public auxiliary results,
described first.

## A valuation estimate

`Langlands.LocalField.pow_mem_addValuationUnitFiltration` works for any field
`L` with an additive valuation `ω : AddValuation L (WithTop ℝ)` and any natural
number `p` with `ω p ≥ 1`. Let `0 < r ≤ s` with `s ≤ 2 r` and `s ≤ r + 1`. If a
unit `x` lies in `addValuationUnitFiltration ω r`, then so does `x ^ p` at
depth `s`. At positive depth this filtration means `ω (x - 1) ≥ r`
(`mem_addValuationUnitFiltration_of_pos`). Write `x = 1 + y`. A private
induction on the exponent gives an element `z` with `ω z ≥ 0` and

    (1 + y) ^ p = 1 + p y + y ^ 2 z,

so `x ^ p - 1 = p y + y ^ 2 z`. Then `ω (p y) ≥ 1 + r ≥ s` and
`ω (y ^ 2 z) ≥ 2 r ≥ s`, and the ultrametric inequality gives
`ω (x ^ p - 1) ≥ s`. The case `p y = 0` needs no separate treatment, since
then `ω (p y) = ⊤`.

## The valuation of the residue characteristic

The estimate `one_le_algebraicExtensionAddValuation_residueChar` from `ResiduePowerProof` shows
`1 ≤ algebraicExtensionAddValuation F Ω p` with `Ω = SeparableClosure F`.
This valuation extends the valuation of `F` normalized by `FML.ord F`
(`algebraicExtensionAddValuation_base_of_ord_eq`). By
`IntegralModel.residueChar_mem_maximalIdeal`, `p` lies in the maximal ideal of
`O`. The ring homomorphism `integerToFixedField F` from the integers of `F` to
`O` sends units to units, so `p` is a nonunit of the integers of `F`, and
`FML.mem_maximalIdeal_iff_ord_pos` gives `FML.ord F p > 0`. If this order is
`⊤`, then `p = 0` in `F`, which is the case of equal characteristic, and the
valuation is `⊤`. Otherwise, in mixed characteristic, the order is an integer
`n ≥ 1`, and the valuation of `p` in `Ω` is `n`. The two characteristics of `F`
differ only at this point of the proof.

## Geometric character congruences

`pow_mem_localGeometricCharacterCongruence` applies the estimate to
`localGeometricCharacterCongruence F S r` for a `K`-torus `S`. This subgroup is
`extendedCharacterCongruence K Ω (algebraicExtensionAddValuation F Ω) S.toGrp r`.
Its membership condition (`mem_extendedCharacterCongruence`,
`mem_characterCongruence`) says that the value of every character of the base
change of `S` to `Ω` at the point lies in `addValuationUnitFiltration` at depth
`r`. Characters are homomorphisms, so the value at `t ^ p` is the `p`th power
of the value at `t`. The estimate with `ω = algebraicExtensionAddValuation F Ω`
and the bound of the preceding section then give
`t ^ p ∈ localGeometricCharacterCongruence F S s`.

## Induced tori

`minimalCongruentPoints_eq_localTorusFiltration_of_induced` proves
`minimalCongruentPoints F S hS.isTorus r = localTorusFiltration F S hS.isTorus r`
for an induced `K`-torus `S` (`hS : IsInducedTorus S`) at every depth `r`. This
is Corollary B.10.13 of Kaletha–Prasad for induced tori. `WeaklyInducedProof` supplies this comparison for both power estimates. By `exists_depthParts`, write `r = q + m` with
`0 ≤ q < 1` and `m` a natural number, and induct on `m`.

* At `m = 0` and `q = 0`, both sides are the integral points of the connected
  Néron model (`minimalCongruentShallowSubgroup`,
  `connectedNeronModel_integralPoints`).
* At `m = 0` and `q > 0`, the minimal congruent term is the join of the first
  congruence subgroup of the connected Néron model and
  `inducedTorusStandardImages F S q`. `inducedStandardCongruence` at depth `0`
  puts the first congruence subgroup in the standard term of depth `1`, hence in
  that of depth `q` by `localTorusFiltration_antitone`.
  `inducedImages_le_standard_at_positiveDepth` handles the induced images.
  Conversely, `localTorusFiltration_eq_geometric_of_induced` identifies the
  standard term with `localGeometricCharacterCongruence F S q`. The image of
  this subgroup under the identity of `S` is one of the subgroups whose join is
  `inducedTorusStandardImages F S q`.
* For the step from `m` to `m + 1`, take the model `minimalCongruentModel F S hT d`
  at `d = q + m`. It is smooth and its integral points are the minimal congruent
  term at `d`, which by induction is the standard term at `d`.
  `minimalCongruentCongruence` and `inducedStandardCongruence` identify the
  minimal congruent and the standard term at `d + 1` with the same congruence
  subgroup of this model.

## Depth at least one

Let `r ≥ 1`. The private lemma `pow_mem_of_one_le` writes `r = q + n` with
`0 ≤ q < 1` by `exists_depthParts`. Here `n ≥ 1`, since `n = 0` would give
`r = q < 1`. Let `M = minimalCongruentModel F T hT q`, a smooth model whose
integral points are `minimalCongruentPoints F T hT q`, which equals
`minimalCongruentShallowSubgroup F T hT q` (`minimalCongruentPoints_of_lt_one`).
By `minimalCongruentPoints_add_pnat`, the terms at depths `q + n` and
`q + (n + 1)` are the congruence subgroups `M.congruenceSubgroupAt n` and
`M.congruenceSubgroupAt (n + 1)`. Since `p` lies in the maximal ideal of `O`,
`IntegralModel.pow_mem_congruenceSubgroupAt_succ` sends `g` at level `n` to
`g ^ p` at level `n + 1`. Hence `g ^ p ∈ minimalCongruentPoints F T hT (r + 1)`,
which lies in the term at depth `s` because `s ≤ r + 1` and the filtration
decreases (`minimalCongruentPoints_antitone`). This case uses only
`s ≤ r + 1`.

## Shallow depth

Let `0 < r < 1`. By `minimalCongruentPoints_of_lt_one`, `T(K)_r` is
`minimalCongruentShallowSubgroup F T hT r`, the join of the first congruence
subgroup of `connectedNeronModel F T hT` and `inducedTorusStandardImages F T r`.
The private lemma `pow_mem_of_mem_shallow` forms the subgroup `H` of points
`x` with `x ^ p ∈ minimalCongruentPoints F T hT s`. It is closed under products
because the rational points of the torus commute: `T.comm` makes the group
object commutative, and `(a b) ^ p = a ^ p b ^ p`. It remains to show that
both parts of the join lie in `H`.

* The first congruence subgroup is `congruenceSubgroupAt 1` of the connected
  Néron model (`congruenceSubgroupAt_one`). The congruence power lemma sends it
  to `congruenceSubgroupAt 2`, which is `minimalCongruentPoints F T hT 2` by
  `minimalCongruentPoints_pnat`. Since `s ≤ r + 1 < 2`, this lies in the term at
  depth `s`.
* `inducedTorusStandardImages F T r` is the join of the images of
  `localGeometricCharacterCongruence F S r` under all homomorphisms `f : S → T`
  from induced `K`-tori `S`. For `t` in such a subgroup, the geometric
  congruence estimate gives `t ^ p ∈ localGeometricCharacterCongruence F S s`.
  By `localTorusFiltration_eq_geometric_of_induced` and the induced comparison
  above, this is `minimalCongruentPoints F S hS.isTorus s`. Since `f(t) ^ p = f(t ^ p)`,
  `minimalCongruentFunctoriality` puts `f(t) ^ p` in
  `minimalCongruentPoints F T hT s`.

The main theorem `minimalCongruentResiduePower_byDepth` compares `r` with `1` and
applies the two private lemmas.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`. The estimate is the
exponent-`p` bound behind Proposition B.10.17 (printed p. 695 / PDF p. 726) on
the range `s ≤ min (2 r, r + 1)`. The proof uses the construction of
Definition B.10.8 and the functoriality and congruence properties of
Proposition B.10.10 (printed p. 690 / PDF p. 721), Corollary B.10.13 for induced
tori (printed p. 692 / PDF p. 723), and the point form of Proposition A.5.19
(printed pp. 641–643 / PDF pp. 672–674) for the congruence subgroups of a smooth
model. The binomial estimate of the shallow case is elementary.
