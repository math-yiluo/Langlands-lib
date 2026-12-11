# The Hecke extension of the Gauss sum character and the root-power character

- `norm_eq_one_of_mem_integerUnits`, `infiniteComponent_normPower_apply`, `normPower_neg_natCast` and `ofReal_zpow_eq_exp`: values of the norm characters `|·|^s` on local units and at the infinite places.
- `isUnramifiedAt_rootPower`: the root-power character `χ` is unramified at the finite places outside `S`. Its local component there is trivial on the units, since the coroot words of integral units lie in the lifted level, where `ω_*` is trivial.
- `isHeckeExtension_rootPower`: `χ⁻¹ |·|^{-n}` is a Hecke extension of `φ`, by `IsRootPowerRelation`.
- `kpGaussFiniteHeckeLFunction_heckeExtension`: for every Hecke extension `χφ` of `φ`, `L_f(χφ⁻¹, 1 - n) = L_f(χ, 1)`, the inverse of `HeckeEulerProduct.inverseEulerProduct χ 1`. A Hecke extension is unique (`KPRankTwoGaussHecke.eq_of_isHeckeExtension`), so `χφ⁻¹ = χ |·|^n`, and `kpGaussFiniteHeckeLFunction_mul_normPower` applies with `β = n (σ(φ) - 1) > 0` (`norm_onIdeles_eq`).

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
