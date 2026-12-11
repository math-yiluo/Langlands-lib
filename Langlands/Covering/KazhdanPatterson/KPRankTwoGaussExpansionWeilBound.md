# Bounds for the sections on the shells in the rank-two Weil cover

The local integrals outside `S` converge absolutely when `σ(φ) > 1`. This module proves the bounds that give this convergence.

- `full_placeIdele_of_ord`: the idele norm of a one-place idele at a finite place is `q^{-ord}`.
- `norm_section_coroot_le`: outside `S`, the section at the coroot word of `β` has absolute value at most `|β|^{σ(φ)}`. On `n`-th powers this is `weight_coroot_pow` with `norm_onIdeles_eq`. Off the inducing torus the section vanishes.
- `norm_section_weyl_le`: for `z` of order `-j`, the section at `ζ f(c)⁻¹ W(-z⁻¹) w₀` has absolute value at most `(q^{-(j - ord c)})^{σ(φ)}`.
- `summable_shell_norm_diagLift`: for `σ(φ) > 1` the shell integrals of the absolute value of `x ↦ F(ζ f(c)⁻¹ w₀ u(x r))` are summable. This is the hypothesis of `jacquetIntegral_eq_shells`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
