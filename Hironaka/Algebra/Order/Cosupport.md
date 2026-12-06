# The local cosupport lemma in stalk form

Module `Hironaka.Algebra.Order.Cosupport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For any derivation δ of a commutative algebra and any ideal J, `derivation_mem_pow` gives δ(Jᴺ⁺¹) ⊆ Jᴺ as a set of images. This follows by induction on N using the product rule on products of an element of J and an element of Jᴺ; the span of the images has the same containment.

For a regular local ℚ-algebra with regular coordinates, `le_maximalIdeal_pow_iff_Dpow_le` gives I ⊆ 𝔪ᵐ iff DʳI ⊆ 𝔪ᵐ⁻ʳ for r < m, by rewriting the order comparison for Dʳ. In particular, for positive m, `le_ord_iff_Dpow_le_maximalIdeal` says the closed point lies in the cosupport at mark m iff Dᵐ⁻¹I ⊆ 𝔪, equivalently iff that derivative ideal is proper (`le_maximalIdeal_pow_iff_Dpow_ne_top`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Order/Cosupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
