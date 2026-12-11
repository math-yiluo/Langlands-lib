# The Euler expansion of the rank-two Whittaker terms over a fibre

This module proves that the product over the finite places of the Jacquet factors of a translate `γ_c` is an Euler product, in the sense of the Library's `DivisorEulerProduct`, of its local pieces.

- `summable_norm_localPiece`: at `v ∉ S`, if `g_v = ζ f_v(c)⁻¹`, the pieces of all degrees are absolutely summable.
- `lElt_eq_zero_of_principalDivisor` and `valuation_modulus_eq_one`: at almost all places, `X` and the modulus are units.
- `summable_pieces_translate`: for a modulus `c`, the pieces of nonzero degree of `γ_c` are absolutely summable over all finite places and degrees. At the good places only the degree one survives (`localPiece_eq_zero_of_two_le`), of size at most `q_v^{-σ(φ)} vol(𝒪_v)` (`norm_localPiece_one_le`), and `σ(φ) > 1`.
- `hasProd_jacquetFactor_translate`: there is a finite set `S₀ ⊇ S` of places outside of which the pieces of degree zero of `γ_c` are `1`, and the Jacquet factors of `γ_c` have as product the sum over all divisors of the coefficients built from the pieces (`DivisorEulerProduct.hasProd_tsum`).

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
