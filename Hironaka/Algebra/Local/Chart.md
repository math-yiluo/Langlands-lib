# The chart ring: injectivity, the transformed derivations, the presentation, the origin

Module `Hironaka.Algebra.Local.Chart`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a commutative ring R, `Derivation.extendAway_mk` computes the extension of a derivation to R[1/a] by the quotient rule on f/aᵐ. `Derivation.eq_extendAway_of_algebraMap` gives uniqueness from the values on R. For the chart adjoining xᵢ/xᵣ for i < r, `IsLocalRing.chartPresentation_surjective` follows by induction on the generators of the chart subalgebra.

If R is regular local and x generates the maximal ideal with length equal to the Krull dimension, xᵣ is nonzero. Then R → R[1/xᵣ] and R → R′ are injective, and R′ is a domain (`IsLocalRing.algebraMap_chartRing_injective`, `IsLocalRing.isDomain_chartRing`). The chart origin is maximal with the same residue field as R (`IsLocalRing.chartOrigin_isMaximal`, `IsLocalRing.quotientMap_chartOrigin_bijective`). Properness is proved by mapping into the fraction field of the one-dimensional regular local quotient obtained by killing the other parameters; surjectivity of the residue map comes from the constant term. Shifting xᵢ to xᵢ−aᵢxᵣ for i < r preserves the chart and identifies its shifted origin, with the same residue-field assertion (`IsLocalRing.chartRingOf_shiftCoords`, `IsLocalRing.quotientMap_chartOriginAt_bijective`).

For regular coordinates on a regular local ℚ-algebra, the chart derivations are ∂′ⱼ = xᵣ∂ⱼ for j < r, ∂′ᵣ = ∂ᵣ + ∑_{i<r} yᵢ∂ᵢ and ∂′ⱼ = ∂ⱼ for j > r, with ∂ⱼ extended to R[1/xᵣ]; `IsLocalRing.RegularCoords.chartDeriv_chartY` computes them on the chart coordinates as Kronecker deltas, ∂′ⱼ(yₖ) = δⱼₖ. The quotient rule and generator induction show that each ∂′ⱼ preserves R′ (`IsLocalRing.RegularCoords.chartDeriv_mem`), giving the ℚ-derivations `IsLocalRing.RegularCoords.chartDerivRing` of R′.

The file also proves a combinatorial lemma, `exists_equiv_image_eq`: for a finite set s ⊆ {0, …, n−1} and k ∈ s there is a permutation carrying the initial segment of length |s| onto s with its last element sent to k.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
