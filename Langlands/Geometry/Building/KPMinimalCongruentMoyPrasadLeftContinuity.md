# Left continuity of the minimal congruent Moy–Prasad groups over `K = F^ur`

This module proves that the groups `G(K)_{x,r}` of KP Definition 7.3.3 at the
constant function `r`, with the minimal congruent torus term, are constant on an
interval `(s, r]` to the left of every `r > 0`.

## A finite set of values

`exists_lt_forall_le_of_finite hV hVr`: a finite set `V` of reals all smaller
than `r` lies below some `s < r` with `r - 1 ≤ s` (the maximum of
`V ∪ {r - 1}`).

## Root filtrations

In the namespace `IntegerValuationBuildingData`, for supplied building data `B`
over a field with an integer-valued valuation:

- **`filtration_exists_left_const x a r`**: for a point `x`, a relative root `a`
  and a real `r`, there is `s < r` with `U_{a,x,u} = U_{a,x,r}` for all
  `u ∈ (s, r]`. The values `x_a(g) = ψ_g(x)` of the nontrivial `g ∈ U_a(k)`
  (`coe_reflectionFunctional_apply`) with `|ψ_g(x)| ≤ |r| + 1` form a finite set
  (`finite_bounded_reflectionFunctionals_of_oppositePairs` with
  `hasOppositeFactorPairs`). Let `s` bound those of them that are smaller than
  `r`, with `s ≥ r - 1`. If `g ∈ U_{a,x,u}` with `u > s`, then either `g = 1`,
  or `x_a(g) ≥ r`, or `r - 1 < x_a(g) < r`; in the last case `x_a(g)` is one of
  the finitely many values, so `x_a(g) ≤ s < u`, a contradiction. The inclusion
  `U_{a,x,r} ⊆ U_{a,x,u}` is `filtration_antitone`.
- `sharpFiltration_exists_left_const x r`: the root-generated subgroup
  `G(k)^♯_{x,r}` is the supremum of the `U_{a,x,r}` over the finitely many
  relative roots (`sharpFiltration_eq_iSup`, `finite_relativeRoots`), so it is
  constant on `(s, r]` for `s` the largest of the thresholds of the roots.

## The Moy–Prasad groups

**`MaximalUnramified.BuildingData.minimalCongruentMoyPrasad_exists_left_const`**:
for building data `B` over `K`, with torus centralizer `Z = T`, a point `x` and
`r > 0`, there is `s < r` with
`B.minimalCongruentMoyPrasad hT x u = B.minimalCongruentMoyPrasad hT x r` for
all `u ∈ (s, r]`. The group is the join of the image of `T(K)ᵐᶜ_u` and of
`G(K)^♯_{x,u}`; the torus term is constant on an interval by
`minimalCongruentPoints_exists_left_const` and the root term by the previous
lemma, and `s` is the larger of the two thresholds.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`): the root
filtrations `U_{a,x,r} = {u | x_a(u) ≥ r}` of Definition 6.1.2, the groups of
Definition 7.3.3, the minimal congruent torus terms of Definition B.10.8
(printed p. 690, PDF p. 721), and filtrations with discrete jumps as in §1.6
replaced in the corrections of 1 November 2024 (`kaletha-prasad-2024-corrections`,
PDF pp. 21–23, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`). The left
continuity statements and their proofs are derived for this Library.
