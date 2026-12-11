# The sum over a fibre of the Gauss sum terms

The classes of moduli of the Gauss sum series map to the quotient of the rational diagonal tuples by `Q` through their translates. This module shows that the term of the Whittaker expression at the translate of a class is the sum of the Gauss sum terms over the fibre of this map.

- `coefficient_eq_finprod` and `finite_mulSupport_of_zero`: the coefficient of a divisor in the Euler expansion is the finite product of the local coefficients.
- `infWeight_mul_finprod_mul`: right translation by an element of `Q` does not change the archimedean weight times the product of the pieces in the degrees of a divisor.
- `fibreMap t C` is the class modulo `Q` of the translate of the selected modulus `C.out` of a class `C`.
- `expansionConstant μ e W` is the constant `κ = ∏_{v ∈ S} q_v^{-e_v} vol(𝒪_v) · W⁻¹`.
- `exists_fibre_of_coefficient_ne_zero`: a divisor with a nonzero coefficient for the translate of a modulus is the divisor of the selected modulus of a class in the same fibre. The proof uses `dvd_of_localPiece_ne_zero`, `exists_principalDivisor_eq` and `translate_inv_mul_mem`.
- `hasSum_fibre`: for a class `C`, the terms `κ · kpGaussDirichletTerm hζ ε⁻¹ ψ X φ T C'` over the classes `C'` in the fibre of `C` sum to `theta` at the translate of `C.out`. This combines `hasProd_jacquetFactor_translate`, `hasProd_of_divisor` and `coefficient_identity`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
