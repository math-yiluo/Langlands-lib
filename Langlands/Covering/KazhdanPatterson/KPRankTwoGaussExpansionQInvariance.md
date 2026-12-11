# Invariance of the terms of the rank-two Whittaker expression under the rational torus

The terms of the rank-two Whittaker expression are indexed by rational diagonal tuples `γ`. This module shows how the local factors change under `γ ↦ γ q` for `q` in the rational points of the inducing torus.

- `finprod_sum_type` and `tprod_mul_of_finite`: finite products over a sum type, and scaling of a multipliable family by a finitely supported family.
- `eq_inl_of_mem_ker`, `finite_mulSupport_left` and `finprod_left_of_mem_ker`: an element of the kernel of the covering map is central at every place, with finitely many nontrivial coefficients.
- `transCentral`, `transCentral_mem_ker`, `commutator_mem_ker` and `y_mul_apply`: at every place, `y(γ q) = ζ · y(q) · y(γ)` for a central `ζ`.
- `y_mem_localTorus`: if `σ(diag q)` lies in the inducing torus, every component of `y(q)` lies in the local inducing torus.
- `scaleFactor γ q v` is the factor by which the place `v` transforms. `section_y_mul` and `weight_y_mul`: the section at a finite place and the local weight transform by it.
- `finprod_scaleFactor`: the scale factors have finite support and product one. This combines the triviality of the total central coefficient of the kernel of the covering map, the product formula for the local inducing characters, and the triviality of `ω_* δ_B^{1/2}` on the rational torus.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
