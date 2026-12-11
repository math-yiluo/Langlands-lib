# The local Jacquet integrals of the rank-two Whittaker calculation outside `S`

This module evaluates the local integral `kpRankTwoWhittakerLocalJacquetIntegral` at a finite place `v` outside `S`, the local factor `G_v(ω_*, η_v, h_v)` of Lemma II.3.4 of Kazhdan–Patterson. Here `h` lies over `diag(t₀, t₁)` with `ord(t₀ / t₁) = l`, and `g = η · w₀ h w₀⁻¹` lies over the diagonal torus and commutes with the lifts of the principal units.

- `section_shell_invariant`: on a shell of order `k < l`, the function `x ↦ F(g w₀ u(x r))` with `ord r = -l` is invariant under translation by the lattice of order `k + 1`. This uses the Bruhat decomposition and the commutation with the principal units.
- `summable_shell_norm`: if on each shell `ord z = -j` the section at `g W(-z⁻¹) w₀` is bounded by `N j` and `∑ q^j N j` converges, the shell integrals of the absolute value are summable.
- `jacquetIntegral_eq_shells`: under this summability, the local integral is `F(g) vol(𝔭^l)` (when `l ≥ 0`) plus the integrals of `ψ_v(-x) F(g w₀ u(x t₁ / t₀))` over the shells of orders `-1, …, l - 1`. It applies `integrable_and_integral_eq_of_shells` of `KPRankTwoGaussExpansionShellIntegrals`.
- `jacquetIntegral_eq_tsum` writes the same value as the sum over all degrees of `shellPiece`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
