# Shell integrals over the diagonal of a modulus as unit sums

This module identifies the shell integrals at a finite place `v ∉ S` with the local Gauss sums of the Library. They are the terms of Lemma II.3.4 b) of Kazhdan–Patterson.

- `ringEquiv_algebraMap` and `localAddChar_neg_algebraMap`: at the image of a field element, the local character `ψ_v` is the phase used in the Gauss sums.
- `shell_eq_unitSum`: for `c, X ∈ K` of orders `j ≥ 1` and `l` at `v`, the integral over the shell of order `l - j` is the value at `g W(-c) w₀` times `vol(𝔭^{l-j+e})` times the sum, over representatives `d` of the units modulo `𝔭^e`, of `ε(κ(d)) ψ_v(-X d / c)`, where `κ(d)` is the commutator of `g` with the lift of `diag(d⁻¹, 1)`.
- `section_diagLift_weyl`: the section at `ζ f(c)⁻¹ W(-c) w₀`, for `f(c) = W(-c) W(1)`.
- `shell_eq_gaussLocalK`: for `g = ζ f(c)⁻¹`, the integral over the shell of order `l - j` is `ε(ζ) vol(𝔭^l)` times the local Gauss sum `gaussLocalK` of `c` for the character `ε⁻¹`.
- `norm_ε_eq_one`, `norm_section_weyl_shift` and `norm_section_diagLift_weyl`: the absolute values used to bound the shells. At `ζ f(c)⁻¹ W(-c β) w₀` the section has the absolute value of the section at the coroot word of `β`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
