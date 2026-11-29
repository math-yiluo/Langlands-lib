# Actual parabolic data of dynamic parabolics and the parabolics of a wall

This module proves group-theoretic lemmas used for the implication (i) ⇒ (iii) of the
Theorem of Renard 2026, VI.5.4 (printed pp.173–175 / PDF pp.179–181). They build the group data of one gallery
step: the parabolic `P_μ = S U_μ` of a wall and the parabolics of `S` with Levi `M`.
The statements are internal to the gallery proof. For the elementary Weyl step,
Renard chooses a standard parabolic `T = S V` containing both parabolics, with
`w ∈ W_S` and `l(M) = 2` in `S` (printed p.175 / PDF p.181).

## Dynamic data

`k` is a field and `G` a connected reductive group over `k` (`IsConnectedReductive G`).

- `exists_dynamicParabolicDatum hG χ`: for a cocharacter `χ` of `G`, there are an actual
  parabolic `p : P → G`, a rational Levi `l : L → P`, a geometric unipotent radical
  `r : U → P` with `subgroupMultiplication l r` an isomorphism, such that the ranges of `p`,
  `l ≫ p` and `r ≫ p` are the dynamic parabolic, centralizer and contracting subgroup of
  `χ`.
- `exists_parabolicDatum_of_centralizer_eq hG χ e he hZ`: if moreover the dynamic
  centralizer of `χ` is the range of a closed subgroup `e : M → G`, the Levi can be taken
  with source `M`: there are `p`, `lM : M → P`, `r` as above with `lM ≫ p = e`.

Proof: the published representability of the dynamic subgroups
(`Dynamic.Affine.isRepresentedBy_parabolicHom` and its centralizer and contracting
versions) gives closed subgroups. `parabolicDynamic` shows the parabolic one is
parabolic, `dynamicCentralizerReductive` shows the centralizer is connected reductive,
and the published `Dynamic.isGeometricUnipotentRadical_of_centralizer`,
`Dynamic.isRationalLeviSubgroup_of_geometricUnipotentRadical` and
`Dynamic.isIso_subgroupMultiplication` give the datum. For the second statement, two
closed subgroups representing the same subfunctor are isomorphic
(`SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy`). The published
`IsRationalLeviSubgroup.iso_comp` and `isIso_subgroupMultiplication_iso_comp` move the
Levi along this isomorphism.

`range_eq_of_range_comp_eq`: postcomposition with a monomorphism reflects equality of
ranges (published `SubgroupFunctor.comap_map_of_mono` and
`RepresentedParabolicLeviIntersection.range_comp_eq_map`).

## Realization in the split component

Now `i : T → G`, `f : A → T`, `a : A → M`, `e : M → G` with `groupHom f ≫ i = a ≫ e`. In the
application `a` is the split component of `M` and `T` is a maximal split torus containing
it. `rootCocharacter i f ν` is defined in module `RepresentedParabolicRootSigns`.

- `rootCocharacter_eq`: `rootCocharacter i f ν = groupHom ν ≫ a ≫ e`.
- `range_le_centralizer_rootCocharacter`: if the torus centralizer of `a ≫ e` is the
  range of `e`, the range of `e` lies in the dynamic centralizer of every
  `rootCocharacter i f ν` (published `torusCentralizer_le_dynamicCentralizer`).
- `exists_rootCocharacter_of_parabolic hG hf ha hq hlQ hQ`: let `a` be a split component
  (`IsSplitComponent a`). Every actual parabolic `q : Q → G` with a rational Levi
  `lQ : M → Q` and `lQ ≫ q = e` has range the dynamic parabolic of some
  `rootCocharacter i f z`, whose dynamic centralizer is the range of `e`. Proof: the
  published `parabolicDynamic` and
  `IsRationalLeviSubgroup.exists_splitComponentCocharacter_of_dynamicParabolic`.
- `centralizer_rootCocharacter_eq`: if the range of such a `q` is the dynamic parabolic of
  `rootCocharacter i f z`, the dynamic centralizer is the range of `e` (published
  `IsRationalLeviSubgroup.centralizer_eq_of_dynamicParabolic`).

## Walls

- `exists_wallDatum hG hf he hcent μ`: the dynamic parabolic of `rootCocharacter i f μ`
  is an actual parabolic datum `P_μ = S U_μ` (by `exists_dynamicParabolicDatum`). The map
  `e` factors as `mS ≫ lμ ≫ pμ` through a closed subgroup `mS : M → S`, because the range
  of `e` lies in the dynamic centralizer.
- `exists_wallParabolic hf s hs hSred mS hmS hmSc w hZw`: let `s : S → G` be a closed
  connected reductive subgroup containing `M` via `mS`. If the dynamic centralizer of
  `rootCocharacter i f w` is the range of `e`, then there is an actual parabolic
  `q : Q → S` with rational Levi `mQ : M → Q`, `mQ ≫ q = mS`, whose image in `G` is
  `S ∩ P(w)`. Proof: the cocharacter `groupHom w ≫ a ≫ mS` of `S` has centralizer the
  range of `mS` (published `Dynamic.centralizer_eq_comap_of_isClosedSubgroup`). Then
  `exists_parabolicDatum_of_centralizer_eq` in `S` applies, and the published
  `Dynamic.range_inf_parabolic` identifies its image.
- `range_eq_or_range_eq_of_wall` (**the two parabolics of a wall**). Let `i` be a maximal
  split torus with finitely many relative roots, `a` the split component of `M` with
  torus centralizer the range of `e`, and `F` the restricted roots
  (`rootFunctionals f i hfin`). Let `x`, `y` be regular, related by a facet step through
  `μ` (`IsFacetStep F x y μ`, module `RepresentedParabolicGallery`), and `P_μ = S U_μ`
  the wall datum with `mS ≫ lμ ≫ pμ = e`. Let `Q_x`, `Q_y` be subgroups of `S` with images
  `S ∩ P(x)` and `S ∩ P(y)`. Then every actual parabolic `pR : R → S` with a rational
  Levi `lR : M → R`, `lR ≫ pR = mS`, has the range of `Q_x` or of `Q_y`.

Proof of the last statement. The published `leviParabolicExtension` extends `R` to an
actual parabolic `R'` of `G` with Levi embedding `e`, contained in `P_μ` and with
`R = S ∩ R'`. By `exists_rootCocharacter_of_parabolic`, `R' = P(z)` with centralizer the
range of `e`. Then `isRegular_of_centralizer_le` (module `RepresentedParabolicRootSigns`)
shows `z` regular, and `signs_of_parabolic_le` turns `P(z) ≤ P(μ)` into the implication
`0 ≤ g z → 0 ≤ g μ` for `g ∈ F`. The combinatorial lemma `samePattern_or_of_isFacetStep`
(module `RepresentedParabolicGallery`) gives the sign pattern of `x` or of `y` for `z`.
`F` is closed under negation by `neg_mem_rootFunctionals`. Then
`parabolic_eq_of_samePattern` identifies `P(z)` with `P(x)` or `P(y)`. Ranges are compared
inside `G` and pulled back along the monomorphism `lμ ≫ pμ`
(`range_eq_of_range_comp_eq`).
