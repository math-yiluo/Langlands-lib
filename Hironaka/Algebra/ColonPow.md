# Colon ideals by powers of a nonzero element

Module `Hironaka.Algebra.ColonPow`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an ideal `A` of a commutative ring, write (A : uᵏ) for the ideal of elements whose product with uᵏ belongs to A. `Ideal.colon_coe_span_singleton_pow` identifies this with the colon by the ideal (u)ᵏ. `Ideal.colon_singleton_pow_mono` proves that the colon grows with the exponent, and `Ideal.span_pow_mul_colon_of_le` gives A = (uᵃ)(A : uᵃ) when A ⊆ (uᵃ).

In a domain with u ≠ 0, `Ideal.colon_span_pow_mul_self` cancels the factor (uᵏ). Exact division followed by cancellation gives the product and power rules (`Ideal.colon_mul_pow_add`, `Ideal.colon_pow_pow_mul`), and the sum rule for equal exponents (`Ideal.colon_sup_pow`). Each input ideal must be contained in its indicated power of (u).

`IsLocalRing.colon_span_singleton_pow_eq_top_of_ord_le` assumes a Noetherian local ring with multiplicative element order, u in the maximal ideal, J ⊆ (u)ᵐ and ord J ≤ m. Factoring J as above and using ord(uᵐ) ≥ m forces the colon to have order zero, so it is the unit ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/ColonPow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
