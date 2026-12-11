# The sum of the rank-two Whittaker terms as a series of Gauss sums

- `multipliable_jacquetFactor`: the Jacquet factors of every term are multipliable. At a translate this is `hasProd_jacquetFactor_translate`. Otherwise a factor vanishes by `mem_range_or_exists_jacquetFactor_eq_zero`, or the term is a translate times an element of `Q`.
- `theta_mul_eq`: the terms are invariant under right translation by `Q` (`theta_mul`).
- `tsum_theta_eq`: for a subgroup `P'` of `Q` of finite index, the sum over `(Fin 2 → Kˣ) ⧸ P'` of the terms `theta` at the representatives is `[Q : P']` times the sum over the classes `C` of `κ · kpGaussDirichletTerm hζ ε⁻¹ ψ X φ T C`. The proof applies `tsum_quotient_eq_relIndex_mul_tsum` with `fibreMap`, `hasSum_fibre`, the vanishing of the terms off the image (`mem_range_or_exists_jacquetFactor_eq_zero`), and the absolute summability of the Gauss sum series for `σ(φ) > 3/2` (`KPRankTwoGaussSummability.summable_norm_kpGaussDirichletTerm`).

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
