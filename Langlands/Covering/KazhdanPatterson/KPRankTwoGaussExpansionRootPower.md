# The local weight on the power coroot words and the root-power Hecke character

This module computes the local weight `(ω_* μ)_v` on the coroot words of `n`-th powers. By the hypothesis `IsKPRootPowerHeckeCharacter D 0 ω 0 1 χ`, `χ` is the root-power Hecke character `ω_α^n` of p. 130 of Kazhdan–Patterson.

- `coroot_pow_mem_localTorus`: the coroot word of `aⁿ` lies in the local inducing torus at every place. `coroot_one` is the coroot word of `1`.
- `borelHalfModulus_coroot_pow`: the half modulus `δ_B^{1/2}` at the image of the coroot word of `aⁿ` is the `n`-th power of the idele norm of the one-place idele of `a`.
- `weight_coroot_pow`: if `ω_*` extends `ω`, then at every place `v` the local weight of the coroot word of `aⁿ` is `χ(ι_v a) ‖ι_v a‖^n`, where `ι_v a` is the one-place idele `kpPlaceIdeleInclusion v a`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
