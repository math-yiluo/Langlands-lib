# The power series ring as a coordinate structure

Module `Hironaka.Algebra.Local.PowerSeries`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For multivariate power series over a commutative semiring, `pderiv_pderiv_comm` proves that formal partial derivatives commute. The decomposition `exists_eq_sum_X_mul` expresses a series whose monomials are all divisible by a variable in a specified finite set as a sum of those variables times series, tracking the support after dividing by a variable.

For finitely many variables, `mem_span_range_X_pow_iff_le_order` identifies (X)ᵏ with the series of order at least k. One direction uses the order inequality for products. The other splits a series of order at least k + 1 into a sum of variable multiples by the support decomposition; each remaining series has order at least k. Over a field, `hironaka_maximalIdeal_eq_span_range_X` identifies (X) with the maximal ideal, so `ordElem_eq_order` identifies local-ring order with the least total degree of a nonzero coefficient, with infinite order at zero.

For a characteristic-zero field K, `RegularCoords.mvPowerSeries` takes the variables and formal partial derivatives restricted to ℚ as regular coordinates. The definition takes regularity, generation of the maximal ideal, and the Krull dimension identity as inputs.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/PowerSeries.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `MvPowerSeries.maximalIdeal_eq_span_range_X` is `MvPowerSeries.hironaka_maximalIdeal_eq_span_range_X` here.
- The header comment of the file says where it was copied from and what was changed.
