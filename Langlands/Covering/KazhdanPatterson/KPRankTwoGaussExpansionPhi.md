# The character of the Gauss sum series as a product of local weights

The Gauss sum series of Theorem II.3.3 carries the character `φ = ω^{(1)}` of p. 131 of Kazhdan–Patterson, which the statement specifies on `n`-th powers at the places of `S` and at infinity. This module expresses `φ` through the local weights of the lifts `f_v(c) = W(-c) W(1)` of `diag(c, c⁻¹)`.

- `weight_diagLift_npow`, `weight_diagLift_npow_inl` and `weight_diagLift_npow_inr`: the local weight of `f_v(bⁿ)` is `χ_v(b) |b|_v^n`, from `diagLift_pow` and `weight_coroot_pow`. At a finite place it is the finite component of `χ`, and at an infinite place the infinite component with the norm raised to the multiplicity.
- `completionRingEquiv_algebraMap` identifies the image of a field element in the two models of the completion at a finite place.
- `weight_diagLift_of_pow_inl` and `weight_diagLift_of_pow_inr`: the same weights for `c` an `n`-th power at the place.
- `inv_mul_zpow_eq` and `inv_mul_zpow_eq'` are auxiliary identities.
- `onDiagonal_eq_prod_weight`: for `c` an `n`-th power at the places of `S` and at infinity, `φ(c)` is the product of `(ω_* μ)_v(f_v(c))⁻¹` over the places of `S` and the infinite places.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
