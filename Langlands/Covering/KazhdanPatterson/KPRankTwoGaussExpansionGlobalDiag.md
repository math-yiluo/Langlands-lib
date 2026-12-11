# The central discrepancies of the conjugated rational translates in the rank-two Weil cover

This module computes, in the restricted product of the local covers, the element `y(γ_c) · w₀ y(t) w₀⁻¹` for the translate `γ_c = (c⁻¹ t₁⁻¹, c t₀⁻¹)` of a modulus `c`.

- `conj_eq_of_projection_eq`: conjugation by two elements with the same projection agrees.
- `diag_weyl_diag_eq_one`: `diag(c⁻¹ t₁⁻¹, c t₀⁻¹) · w diag(t₀, t₁) w⁻¹ · diag(c, c⁻¹) = 1` over `K`.
- `map_permutation` and `right_of_coverMap_weyl`: a family over the Weyl element lies over the local permutation matrix at every place.
- `exists_ker_diag`: for lifts `y` of the rational diagonal matrices and a family `s'` over the Weyl element, the family `y(γ_c) s' y(t) s'⁻¹` is a central family of total coefficient one times the inverse of the family of local lifts `f_v(c)` of `diag(c, c⁻¹)`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
