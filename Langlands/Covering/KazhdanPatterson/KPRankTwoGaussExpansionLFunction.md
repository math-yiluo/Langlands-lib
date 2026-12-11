# The finite Hecke `L`-function of the Gauss sum series at `1 - n`

The Gauss sum series `kpGaussDirichletSeries` contains the value `kpGaussFiniteHeckeLFunction χφ⁻¹ (1 - n)` of the meromorphic finite `L`-function. This module evaluates it as an Euler product in the half-plane of absolute convergence.

- `toMeromorphicNFOn_eq_of_eventuallyEq`: if a meromorphic function on `ℂ` agrees near a point `z₀` with a function analytic on a preconnected open set containing `z₀`, its meromorphic normal form takes the values of that function on the whole set. The proof uses the identity theorem for meromorphic functions (`meromorphicOrderAt_eq_top_of_isPreconnected`).
- `kpGaussFiniteHeckeLFunction_eq`: if `‖χ_v(ϖ_v)‖ = N(v)^{-β}` at every finite place, then at every `s` with `1 < β + Re s` the finite `L`-function of `χ` is the inverse of the reciprocal Euler product `HeckeEulerProduct.inverseEulerProduct χ s`.
- `finiteComponent_normPower_apply`, `norm_eq_one_of_discreteValuation` and `coeff_mul_normPower`: the Euler coefficient of `χ |·|^m` at `v` and `s` is that of `χ` at `s + m`. `inverseEulerProduct_mul_normPower` gives the same shift for the reciprocal Euler product.
- `kpGaussFiniteHeckeLFunction_mul_normPower`: if `‖χ_v(ϖ_v)‖ = N(v)^{-β}` with `β > 0`, then `L_f(χ |·|^m, 1 - m)` is the inverse of the reciprocal Euler product of `χ` at `1`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
