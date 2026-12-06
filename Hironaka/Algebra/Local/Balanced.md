# D-balanced ideals

Module `Hironaka.Algebra.Local.Balanced`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For regular coordinates c on a regular local ℚ-algebra, `IsLocalRing.RegularCoords.IsDBalanced` means (DⁱI)ᵐ ⊆ Iᵐ⁻ⁱ for every i < m. If m ≥ 1 and ord I < m, the (m−1)-st derivative is the unit ideal and its balancing inclusion forces I to be the unit ideal (`IsLocalRing.RegularCoords.IsDBalanced.eq_top_of_ord_lt`). Thus the order is zero or at least m (`IsDBalanced.ord_eq_zero_or_le`), so m ≤ ord I ⟺ 1 ≤ ord I (`IsDBalanced.le_ord_iff_one_le`); it is zero or exactly m only under the additional bound ord I ≤ m (`IsDBalanced.ord_eq_zero_or_eq`).

`IsLocalRing.RegularCoords.IsDBalanced.map` preserves balance under a ring map φ : R → R′ to another regular local ℚ-algebra with coordinates c′, provided ∂′ⱼ(φ f) = φ(∂_{e(j)} f) for some map e of coordinate indices, using the comparison of iterated derivative ideals. A coordinate power (xᵢᵐ) is balanced by the formula for its derivatives. For distinct indices, the ideal (xᵢxⱼ) fails balance at mark two if xᵢ² is not in it; the corresponding nonmembership for power-series variables over a field follows by extracting the coefficient of Xᵢ².

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Balanced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
