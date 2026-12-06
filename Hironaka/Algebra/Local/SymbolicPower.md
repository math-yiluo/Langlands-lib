# Order along a coordinate subspace: symbolic equals ordinary power

Module `Hironaka.Algebra.Local.SymbolicPower`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a power series over a commutative ring and weights wᵢ ∈ ℕ, `weightedOrderIdeal` is the ideal of series of weighted order at least m. For a nontrivial coefficient ring, `mem_span_X_pow_iff_le_weightedOrder` identifies the mth power of (xᵢ : i ∈ T) with weighted order at least m for indicator weights of T. For the reverse inclusion, divide each monomial by one variable in T occurring in it, collecting finitely many variable multiples with the required lower bound after division.

In a regular local ℚ-algebra R with a regular system of parameters x, put P = (x₀, …, xᵣ). This ideal is prime. The Cohen isomorphism takes the variables to the completed parameters, and extension to the completion reflects membership. Thus `mem_chartCenter_pow_iff_le_weightedOrder` detects Pᵐ with the same indicator weights on the completed image of an element. If s ∉ P, its weighted order is zero, so additivity of weighted order shows that sf ∈ Pᵐ implies f ∈ Pᵐ. Clearing denominators proves `comap_map_localization_chartCenter_pow`, i.e. PᵐR_P ∩ R = Pᵐ. Consequently `le_ordAlong_chartCenter_iff` gives m ≤ ord_P(I) iff I ⊆ Pᵐ.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/SymbolicPower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
