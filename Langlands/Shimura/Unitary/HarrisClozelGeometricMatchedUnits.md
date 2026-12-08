# The geometric comparison with matched units

## Overview

`geometricSide_eq_half_of_matching` (module `HarrisClozelGeometricComparison`) proves `t_d = t_u / 2` for the geometric sides of the twisted trace formula on the Harris division group and of the trace formula on the unitary group `G₀`. It takes units `δu j` whose twisted norms are the unitary coordinates of the representatives of the unitary side, together with two hypotheses about them: a dichotomy for their twisted norms, and the condition that `δu k' = δd k` whenever a least fibre index `k` and a least ambient index `k'` have equal twisted norms.

This module constructs such units and removes them from the statement. Each `δu k'` is the unit `δd k` of a least fibre index with the same twisted norm when there is one. Otherwise it is a rational twisted preimage of the coordinate. In `geometricSide_eq_half_of_totalWeights`, the hypotheses on the unitary side are stated for every unit whose twisted norm is the coordinate of a representative. The dichotomy is stated for a set of units that does not depend on a choice of `δu`. The comparison of the total weights and their vanishing at unmatched classes remain hypotheses; they are not proved here.

## Setting

The setting is that of `HarrisClozelGeometricComparison`. `E` is a totally real number field, `F` a totally complex quadratic extension of `E`, `A` a finite-dimensional central `F`-algebra that is a division ring, and `D : CentralSimpleUnitaryData E F A n` the unitary datum with involution `D.involution`, twisted norm `N(δ)` (`twistedNorm`) and unitary group `D.involution.unitary` in `Aˣ`. `hG₀` and `hG` state that `G₀` and the Harris division group `Gd` are connected reductive.

On the unitary side, `N₀` and `Γ₀` are the norm-one adelic and principal points of `G₀`, `f` is a function on `N₀`, and `r` is a family of contributing twisted classes of `f` for the identity involution with representatives `r_k ∈ Γ₀`. `contributingUnitaryRepresentative D r k` is the coordinate of `r_k` in `D.involution.unitary`, viewed in `Aˣ`. For a unit `δ`, `ambientRepresentativeIndices D r δ` is the set of indices whose coordinate is conjugate in `Aˣ` to `N(δ)`. For a family `δ` of units, `unitaryAmbientRepresentatives D r δ` is the set of indices `k` that lie in `ambientRepresentativeIndices D r (δ k)` and are its least element (module `HarrisClozelNormClassMatching`).

On the division side, `Γ` is the group of principal norm-one points of `Gd`, `coord` identifies the adelic points of `Gd` with `(𝔸_E ⊗_E A)ˣ`, `s` is the extension of the involution to `𝔸_E ⊗_E A`, and `divisionFibreRepresentatives D δd rd` is the set of least twisted norm fibre indices of units `δd k` with points `rd k ∈ Γ` in their fibres.

`divisionFibreTotalWeight` and `unitaryContributingTotalWeight` are the total weights of module `HarrisClozelGeometricComparison`. `divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp` is the isomorphism from the fibre centralizer of `δ` to the centralizer of `p` (module `HarrisClozelDivisionUnitaryCentralizers`).

## Results

- `unitaryAmbientRepresentatives_congr`: two families of units with the same twisted norms have the same least ambient indices.
- `exists_twistedNorm_eq_contributingUnitaryRepresentative`: every coordinate `contributingUnitaryRepresentative D r k` is the twisted norm of a unit of `A`. This is `isRationalTwistedNorm_unitary`.
- `unitaryLeastCoordinates D r` (definition): the set of coordinates `contributingUnitaryRepresentative D r k` for `k ∈ unitaryAmbientRepresentatives D r δ⁰`, where `δ⁰ k` is the unit chosen by the previous result.
- `image_unitaryAmbientRepresentatives`: for any family `δ` with `contributingUnitaryRepresentative D r k = N(δ k)` for all `k`, the image of `unitaryAmbientRepresentatives D r δ` under `k ↦ N(δ k)` is `unitaryLeastCoordinates D r`.
- `exists_mem_unitaryAmbientRepresentatives_isConj`: under the same hypothesis on `δ`, for every index `k` there is `k' ∈ unitaryAmbientRepresentatives D r δ` with `N(δ k)` conjugate to `N(δ k')`.
- `exists_matchedNormUnits`: let `δd k` be units and `rd k ∈ Γ` points with `s.twistedNorm (coord (rd k)) = s.twistedNorm (1 ⊗ δd k)` for all `k`. Then there are units `δu k'` with `contributingUnitaryRepresentative D r k' = N(δu k')` for all `k'`, such that `δu k' = δd k` whenever `k ∈ divisionFibreRepresentatives D δd rd` and `N(δd k) = N(δu k')`.
- `geometricSide_eq_half_of_totalWeights`: take the measure families `μF`, `νF`, `νΓF`, the division data `δd`, `rd`, `hδd`, `φd`, `t_d` with `htd`, and the unitary data `f`, `r`, `t_u` with `hexp`, all as in `geometricSide_eq_half_of_matching`. Assume:
  - (`hreg`) every coordinate `contributingUnitaryRepresentative D r k` is regular over `F`;
  - (`hw`) for every unit `δ` with regular twisted norm equal to the coordinate of some representative, the fixed field `regularNormFixedField σ δ` has a real place;
  - (`hνC`) for every unit `δ` with regular twisted norm and every `p ∈ Γ₀` with coordinate `N(δ)`, some measure on `C(p) \ N₀` is compatible with Haar measure on `N₀` and the image of `μF δ` under `divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp`;
  - (`hT`) for each `k`, either `N(δd k) ∈ unitaryLeastCoordinates D r`, or no conjugate `y⁻¹ N(δd k) y` by a unit `y` lies in this set;
  - (`hassoc`) for every unit `δ` with regular twisted norm and every index `k` whose coordinate is `N(δ)`, `divisionFibreTotalWeight D δ (νF δ) φd` equals `unitaryContributingTotalWeight` of `δ` at `r_k` for the image of `μF δ`;
  - (`hd0`) `divisionFibreTotalWeight D (δd k) (νF (δd k)) φd = 0` for every `k ∈ divisionFibreRepresentatives D δd rd` such that `N(δd k)` is conjugate to no coordinate `contributingUnitaryRepresentative D r k'`;
  - (`hu0`) for every unit `δ` with regular twisted norm and every index `k` whose coordinate is `N(δ)`, if `N(δ)` is conjugate to `N(δd k₀)` for no `k₀ ∈ divisionFibreRepresentatives D δd rd`, then `unitaryContributingTotalWeight` of `δ` at `r_k` for the image of `μF δ` is `0`.

  Then `t_d = t_u / 2`.

## Proofs

`unitaryAmbientRepresentatives_congr`: membership in `ambientRepresentativeIndices D r δ` is `IsAmbientUnitaryConjugate`, which involves `δ` only through `N(δ)`. So the ambient index sets of `δ k` and `δ' k` agree, and so do the filters that define the least indices.

`image_unitaryAmbientRepresentatives` rewrites `unitaryAmbientRepresentatives D r δ⁰` as `unitaryAmbientRepresentatives D r δ` by the previous result, since `N(δ k)` and `N(δ⁰ k)` are both the coordinate of `r_k`. Then `Set.image_congr` applies.

`exists_mem_unitaryAmbientRepresentatives_isConj` takes for `k'` the least element of `ambientRepresentativeIndices D r (δ k)`, which contains `k` (`ambientRepresentativeIndices_partition`). By the same partition result, the ambient index set of `δ k'` is that of `δ k`, so `k'` is a least ambient index. Membership of `k'` gives `y⁻¹ N(δ k) y = N(δ k')` for some unit `y`, which is the conjugacy.

`exists_matchedNormUnits` defines `δu k'` as `δd k₀` for a chosen least fibre index `k₀` with `N(δd k₀)` equal to the coordinate of `r_{k'}` when one exists, and as the unit of `exists_twistedNorm_eq_contributingUnitaryRepresentative` otherwise. In both cases `N(δu k')` is the coordinate. If `k` is a least fibre index with `N(δd k) = N(δu k')`, then the first case applies: otherwise `k` itself would be such an index. Then `N(δd k) = N(δd k₀)`, and the injectivity of the conjugacy labels on the least fibre indices (`injOn_conjClasses_divisionFibreRepresentatives`) gives `k = k₀`.

`geometricSide_eq_half_of_totalWeights` takes the units `δu` of `exists_matchedNormUnits` and applies `geometricSide_eq_half_of_matching`. The twisted norms of `δu k` are regular by `hreg`. Its hypotheses `hw`, `hνC`, `hassoc` and `hu0` are the present ones at `δ = δu k` and `p = r_k`. Its dichotomy is `hT`, after `image_unitaryAmbientRepresentatives` identifies the set of twisted norms at the least ambient indices with `unitaryLeastCoordinates D r`. Its matching hypothesis is the conclusion of `exists_matchedNormUnits`. For its vanishing hypothesis on the division side, suppose that `N(δd k)` is conjugate to the coordinate of some `r_{k'}`. Then `exists_mem_unitaryAmbientRepresentatives_isConj` gives a least ambient index `k''` with `N(δd k)` conjugate to `N(δu k'')`. So `hd0` applies when no least ambient index is conjugate.

## Origin

The choice of matched units is part of the bookkeeping for the comparison of geometric sides in Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §4 (proof of Lemma 4.6). There a twisted class of the division group and a class of `G₀` are matched through their norms. The construction of the units, the set `unitaryLeastCoordinates` and the restatement of the comparison are derived here for the Library's indexing of the two geometric sides. They are not stated in Clozel's text.
