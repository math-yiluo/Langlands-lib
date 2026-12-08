# Matching division fibres with unitary ambient classes

## Overview

Clozel (1991, §4) compares the geometric side of the twisted trace formula on the Harris division group with the geometric side of the trace formula on the unitary group `G₀`. A twisted class of the division group is matched with a class of `G₀` through its twisted norm. Both geometric sides are first grouped by the conjugacy class in `Aˣ` of a twisted norm:

- On the division side, the Library writes the geometric side as a sum over the least indices of the twisted norm fibres, `divisionFibreRepresentatives D δ r` (`canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_algebraChart`).
- On the unitary side, the Library writes the sum of the orbital terms as a sum over the least indices of the ambient classes of the coordinates of the representatives (`sum_twistedOrbitalTerm_eq_sum_leastIndices`).

This module labels both kinds of index by the conjugacy class in `Aˣ` of the twisted norm, and shows that the labels are injective on the least indices. It then matches the two sums term by term: they agree when matched terms agree and unmatched terms vanish. Which terms agree or vanish is not proved here; it is a hypothesis of the matching theorem.

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and `A` a finite-dimensional central `F`-algebra that is a division ring, with compatible `E`-algebra and `ℚ`-algebra structures. `D : CentralSimpleUnitaryData E F A n` is the unitary datum. Its involution `D.involution` has twisted norm `N(δ) = δ σ(δ)⁻¹` (`twistedNorm`), and `D.involution.unitary` is its unitary group in `Aˣ`, the rational points of `G₀`. `IsConj a b` and `ConjClasses.mk a` are Mathlib's conjugacy relation and conjugacy class in the group `Aˣ`.

On the division side, `Gd` is the Harris division group over `F`, `Nd` its norm-one adelic points, `Γ` the principal norm-one points, and `θN` Clozel's involution of `Nd`. `coord` (`divisionAdelicTensorUnitsEquiv`) identifies the adelic points of `Gd` with `(𝔸_E ⊗_E A)ˣ`, `s` is the extension of the involution to `𝔸_E ⊗_E A`, and `baseChangeUnit (Adeles E) y` is `1 ⊗ y`. For units `δ k` and points `r k ∈ Γ`, `divisionFibreIndices D (δ k) r` is the set of indices whose rational twisted class meets the twisted norm fibre of `δ k`.

On the unitary side, `r` is a family of contributing twisted classes of the norm-one rational points of `G₀` for the identity involution. `contributingUnitaryRepresentative D r k` is the coordinate of the representative `k`, a unitary element of `Aˣ`. `ambientRepresentativeIndices D r δ` is the set of indices whose coordinates are conjugate in `Aˣ` to `N(δ)`.

## Results

- `sum_eq_sum_of_injOn_match`: let `c` and `d` label the elements of finite sets `s` and `t`, injectively on each set. Suppose that `F i = G j` whenever `i ∈ s`, `j ∈ t` and `c i = d j`. Suppose that `F i = 0` for `i ∈ s` whose label is the label of no element of `t`, and `G j = 0` for `j ∈ t` whose label is the label of no element of `s`. Then `∑ i ∈ s, F i = ∑ j ∈ t, G j`.
- `injOn_conjClasses_divisionFibreRepresentatives`: if `s.twistedNorm (coord (r k)) = s.twistedNorm (1 ⊗ δ k)` for all `k`, then `k ↦ ConjClasses.mk (N(δ k))` is injective on `divisionFibreRepresentatives D δ r`.
- `unitaryAmbientRepresentatives D r δ` (definition): the indices `k` that lie in `ambientRepresentativeIndices D r (δ k)` and are its least element. `unitaryAmbientRepresentatives_eq` writes it out as the index set of `sum_twistedOrbitalTerm_eq_sum_leastIndices`.
- `injOn_conjClasses_unitaryAmbientRepresentatives`: if `contributingUnitaryRepresentative D r k = N(δ k)` for all `k`, then `k ↦ ConjClasses.mk (N(δ k))` is injective on `unitaryAmbientRepresentatives D r δ`.
- `sum_divisionFibreRepresentatives_eq_sum_unitaryAmbientRepresentatives`: assume the hypotheses of the two injectivity results, for division data `δd`, `rd` and unitary data `r`, `δu`. Let `T` be the set of twisted norms `N(δu k')` of the least ambient indices `k'`. Assume that for each `k` either `N(δd k) ∈ T` or no conjugate `y⁻¹ N(δd k) y` by a unit `y` lies in `T`. Let `Fd` and `Fu` take values in a commutative additive monoid, and assume:
  - `Fd k = Fu k'` for a least fibre index `k` and a least ambient index `k'` with `N(δd k) = N(δu k')`;
  - `Fd k = 0` for a least fibre index `k` such that `N(δd k)` is conjugate to `N(δu k')` for no least ambient index `k'`;
  - `Fu k' = 0` for a least ambient index `k'` such that `N(δu k')` is conjugate to `N(δd k)` for no least fibre index `k`.

  Then the sum of `Fd` over `divisionFibreRepresentatives D δd rd` equals the sum of `Fu` over `unitaryAmbientRepresentatives D r δu`.

The dichotomy for `T` is the conclusion of `exists_twistedConjugate_norm_mem` and `exists_simpleTraceGeometricExpansion_norm_mem` (module `HarrisClozelUnitaryNormRepresentatives`) for this set `T`. It ensures that matched indices have equal, not merely conjugate, twisted norms.

## Proofs

`sum_eq_sum_of_injOn_match` applies Mathlib's `Finset.sum_bij_ne_zero`. For `i ∈ s` with `F i ≠ 0`, the vanishing hypothesis gives some `j ∈ t` with `c i = d j`, and the map chooses one. It is injective because `c` is injective on `s`. An index `j ∈ t` with `G j ≠ 0` has an `i ∈ s` with the same label and `F i = G j ≠ 0`, and the chosen index for `i` is `j` because `d` is injective on `t`.

`injOn_conjClasses_divisionFibreRepresentatives`: let `k`, `k'` be least fibre indices with `c N(δ k) c⁻¹ = N(δ k')`. Twisted conjugation of `rd k'` by the principal point given by `c` (`divisionRationalNormOne`) gives a point of `Γ`, which is a rational norm-one point. Its coordinate twisted norm is `1 ⊗ c⁻¹ N(δ k') c = 1 ⊗ N(δ k)` (`twistedNorm_coord_twistedConj_divisionRationalNormOne`, `twistedNorm_baseChange`). So `k'` lies in the fibre indices of `δ k` (`mem_divisionFibreIndices`). By `divisionFibreIndices_eq_of_mem` the fibre indices of `δ k'` and `δ k` agree. Both `k` and `k'` are the least element of this set, so `k = k'`.

`injOn_conjClasses_unitaryAmbientRepresentatives`: if `c N(δ k) c⁻¹ = N(δ k')`, then the coordinate `N(δ k')` of `k'` is unitary and conjugate to `N(δ k)`, so `k'` lies in `ambientRepresentativeIndices D r (δ k)`. By `ambientRepresentativeIndices_partition` the ambient index sets of `δ k'` and `δ k` agree, and `k = k'` as both are least.

`sum_divisionFibreRepresentatives_eq_sum_unitaryAmbientRepresentatives` applies `sum_eq_sum_of_injOn_match` with the labels `ConjClasses.mk (N(δd k))` and `ConjClasses.mk (N(δu k'))`. For matched indices `k`, `k'` the norm `N(δd k)` is conjugate to `N(δu k') ∈ T`, so the dichotomy gives `N(δd k) = N(δu k'')` for a least ambient index `k''`. Injectivity on the ambient side gives `k'' = k'`, and the hypothesis on matched indices applies. The two vanishing hypotheses translate the unmatched cases through `ConjClasses.mk_eq_mk_iff_isConj`.

## Origin

The matching of twisted classes of the division group with classes of `G₀` through their norms is the comparison of geometric sides in Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §4 (proof of Lemma 4.6). The indexing by least fibre and ambient indices, the injectivity of the conjugacy labels and the term-by-term matching are derived here for the Library's expansions of the two geometric sides. They are not stated in Clozel's text.
