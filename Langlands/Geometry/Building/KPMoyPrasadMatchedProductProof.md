# Matched-torus equivariance of the unramified product comparison

The theorem `unramifiedMoyPrasadProductMatchedTorus` proves
`UnramifiedMoyPrasadProductMatchedTorusStatement` (module
`KPMoyPrasadProductEquivarianceCases`). This is clause 1 of the equivariance
of the specified product Moy–Prasad comparison (Kaletha–Prasad,
Theorem 13.5.1(2)) when the automorphism `θ` of `H` carries the maximal split
torus of the building data `B` to that of `B'`: some isomorphism
`e : B.S ≅ B'.S` satisfies `θ ∘ B.i = B'.i ∘ e`. As in the general statement,
`θ` maps the apartment point `x` to `x'` (`AutomorphismMapsPoint`), and the
conclusion is that `θ` maps the minimal congruent Moy–Prasad subgroups and
the depth Lie lattices at depths `r` and `s` onto those of `B'`, and that the
two specified product comparisons `φ` and `φ'` form a commuting square with
the maps induced by `θ`.

## Proof

The minimal congruent Moy–Prasad subgroups and the depth Lie lattices are
transported along `θ` by `map_minimalCongruentMoyPrasad_of_mapsPoint` and
`map_moyPrasadDepthLie_of_mapsPoint`; this gives the first part of the
conclusion. The square of homomorphisms is
`IsMoyPrasadProductHom.commutes_of_matchingTori_of_rootModels` (module
`KPMoyPrasadMatchedProduct`) applied to the torus isomorphism `e` given by the
matching hypothesis. That lemma needs, for each indivisible relative root
`a`, one of two kinds of root data, which the proof supplies as follows.

- If `2a` is a relative root, the root has a weight-compatible unitary chart,
  given by `exists_moyPrasadUnitaryChart` (module `KPMoyPrasadUnitaryChart`).
- Otherwise no positive multiple `n a` with `n ≥ 2` is a relative root: the
  case `n = 2` is the hypothesis, and `n ≥ 3` is excluded in a relative root
  system (`HasRelativeRootSystem.nsmul_not_mem_of_three_le`). The root
  subgroup has a smooth closed representative `U` with an affine inclusion
  (`subgroup_has_smooth_closed_representative`), and
  `exists_congruenceData_of_nonmultipliable` (module
  `KPMoyPrasadAdditiveRootComparison`) gives congruence data for the root
  comparison at the depths `r ≤ s`.

Smoothness of the ambient group, needed for the representative of the root
subgroup, comes from its being connected reductive.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §13.5,
Theorem 13.5.1 and its proof (printed pp. 474–476): the comparison is built
factorwise from the torus and root subgroups, so a group automorphism that
matches these factors commutes with it.
