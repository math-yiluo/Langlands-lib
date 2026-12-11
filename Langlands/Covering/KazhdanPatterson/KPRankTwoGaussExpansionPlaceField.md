# The completion at a finite place as a nonarchimedean local field

The local integrals of Theorem II.3.3 of Kazhdan–Patterson live on `KTheory.placeCompletion K (.inl v)`, the completion of a number field `K` at a finite place `v`. This module provides the API of the Library's `FML` local field framework on this type and describes the local components of the additive character `ψ`.

- `placeValuativeRel` and `placeIsNonarchimedeanLocalField` are the valuative relation and the nonarchimedean local field structure of the completion, transported from the completion of the place. The later modules use them as local instances.
- `norm_le_norm_iff_ord`, `norm_lt_one_iff_ord`, `norm_of_ord_eq`, `mem_integralRing_iff_ord`, `mem_integralRing_iff_mem_lattice`, `mem_units_iff_ord`, `valuation_le_iff_ord` and `valuation_eq_one_iff_ord` (and their primed forms for the local instances) relate the norm, the valuation, the integral ring `kpNumberFieldIntegralRings` and the units to the order `FML.ord`.
- `residueCardinality_eq`, `residueAbs_eq_norm` and `one_lt_absNorm`: the residue field has `N(v)` elements, and the residue-normalized absolute value is the norm.
- `ord_algebraMap` and `ord_algebraMap'`: the order of a field element is the exponent of its `v`-adic valuation.
- `kpAdeleSingle_finite`, `ringEquiv_mem_integers_iff` and `conductor_iff`: outside `S`, the condition of `IsKPRankTwoGaussAdditiveCharacter` that the conductor of `ψ_v` is the ring of integers becomes triviality on the lattice of order `0` and nontriviality on the lattice of order `-1`. `addChar_eq_one_of_mem` gives the first.
- `localAddChar ψ v` is `ψ_v` as a complex additive character. `localAddChar_apply`, `norm_localAddChar`, `localAddChar_eq_one` and `exists_localAddChar_ne_one` give its values.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
