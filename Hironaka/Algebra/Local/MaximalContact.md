# The ideal of maximal contacts and MC-invariance

Module `Hironaka.Algebra.Local.MaximalContact`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a regular local ℚ-algebra with coordinates c. `IsLocalRing.RegularCoords.MC` is the maximal contact ideal MC_m(I) = Dᵐ⁻¹(I), and `IsLocalRing.RegularCoords.IsMCInvariant` I m means MC_m(I)·D(I) ⊆ I ([Kol07, 51 and Definition 79], [Kol07, 53]). For m ≥ 1, MC_m(I) has order 1 when ord I = m (`ord_MC_of_ord_eq`) and is the unit ideal when ord I < m (`MC_eq_top_of_ord_lt`).

`exists_mem_MC_ordElem_eq_one`: if ord I = m ≥ 1, some h ∈ MC_m(I) has order 1, taken among a finite generating set of MC_m(I). Under the hypothesis that the ∂ᵢ span the ℚ-derivations (`SpansDerivations ℚ`), `exists_maximalContact` adds that h is the first coordinate of another coordinate system c′ with ∂′₁h = 1 ([Kol07, 51.2]). Writing h = ∑ aⱼxⱼ, some aᵢ is a unit since h ∉ 𝔪², so replacing xᵢ by h still generates 𝔪 (`exists_span_update`); the change of coordinates `changeCoordsOfSpans` and a reindexing (`reindex`) give c′ (`exists_coords_x_eq`, `exists_coords_x_zero_eq`).

Examples: for m ≥ 1, MC_m((xᵢᵐ)) = (xᵢ) and (xᵢᵐ) is MC-invariant for m (`MC_span_singleton_x_pow`, `isMCInvariant_span_singleton_x_pow`); for i ≠ j, (xᵢxⱼ) is not MC-invariant for m = 2 provided xᵢ² ∉ (xᵢxⱼ) (`not_isMCInvariant_span_singleton_x_mul_x`).

All names above are in the namespace `IsLocalRing.RegularCoords`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/MaximalContact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
