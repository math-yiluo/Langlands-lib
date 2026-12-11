# Values of the local test sections of the rank-two Whittaker calculation

This module evaluates the local test sections `F_v` of §II.3 of Kazhdan–Patterson at the elements that occur in the local integrals of Lemma II.3.4. The sections are assumed to satisfy the transformation law `F_v(x g) = (ω_* μ)_v(x) F_v(g)` on the local inducing torus, invariance under the lifted unipotent subgroup and the level conditions. The cocycle datum `D` is arbitrary, with coefficients killed by `n`.

## Lifts in the levels

- `localUpper` and `localLower` are the canonical unipotent lifts `upperHom` and `lowerHom` at a place.
- `upperTrans_mem_level`, `lowerTrans_mem_level`, `localUpper_mem_liftedLevel`, `localLower_mem_liftedLevel`, `weylWord_mem_liftedLevel`, `coroot_mem_liftedLevel`, `diagLift_mem_liftedLevel`, `diag_mem_level` and `sectionMap_diag_mem_liftedLevel'`: at a tame place, the canonical lifts of integral elements lie in the lifted integral level.
- `eq_sectionMap_of_mem_liftedLevel` and `eq_of_mem_liftedLevel`: an element of the lifted level is the section of its projection.
- `mem_exponentMod_ker_of_norm`, `norm_eq_one_of_mem_units` and `mem_exponentMod_ker_of_mem_units` relate units of norm one to the kernel of the valuation exponent.

## Values of the sections

- `section_inl_mul`: the sections are genuine. `section_mul_liftedLevel`: outside `S` they are right invariant under the lifted level.
- `section_of_mem_torus`: outside `S` the section is the local weight on the local inducing torus. `section_eq_zero_of_separating`: it vanishes at an element over the diagonal torus that commutes with a lifted integral element only up to a nontrivial central element.
- `section_weyl_upper_of_integral`: outside `S`, right translation by `w₀ u(y)` with `y` integral does not change the section. `section_weyl_upper_of_nonintegral`: for `z⁻¹` integral, `w₀ u(z)` can be replaced by `W(-z⁻¹) w₀`, by the Bruhat decomposition `weyl_mul_upper`.
- `section_weyl_shift`: replacing `z` by `z b` with `b` a unit multiplies the value by the central character of a commutator.
- `jacquet_integrand_eq`: in the integrand of the local integral, right translation by `h` over `diag(t₀, t₁)` moves to the left as conjugation of the Weyl lift and rescales the unipotent parameter by `t₁ / t₀`.
- `principalCongruence_entries`, `mem_ideal_and_torus_of_section_ne_zero` and `section_weyl_upper_of_mem`: at a place of `S`, the section at `m w₀ u(y)` with `m` over the diagonal torus is the local weight of `m` when `y` lies in the level ideal, and zero otherwise. This uses the support condition `F_v ⊆ B̃ L_v^* w₀` and the Kubota condition on the splitting of the level.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
