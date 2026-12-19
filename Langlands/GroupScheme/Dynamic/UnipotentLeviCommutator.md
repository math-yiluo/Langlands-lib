# Commutators with points of the centralizer of a cocharacter

Let `G` be an affine group over a commutative ring `R`, given by a group functor `F` on commutative `R`-algebras that is corepresented by `B` (`e`). Let `χ : 𝔾_m → G` be a cocharacter, with centralizer `Z_G(χ)` (`Dynamic.centralizer χ`) and dynamic unipotent group `U_G(χ)` (`Dynamic.unipotent χ`, with corepresented points `unipotentFunctor χ` and coordinate algebra `B ⧸ unipotentIdeal χ`). For a point `z` of `Z_G(χ)` and a point `u` of `U_G(χ)` with values in the same algebra `A`, the module studies the commutator

`leviComm χ z hz u = u⁻¹ (z u z⁻¹)`.

It is again a point of `U_G(χ)`, because `Z_G(χ)` normalizes `U_G(χ)` (`conj_mem_unipotent_of_mem_centralizer`, from `Dynamic.centralizer_le_normalizer_unipotent`).

**Centralizer points.** `coaction_eval_eq_C_of_mem_centralizer`: the coordinates of a point `z` of `Z_G(χ)` turn the coaction `B → B[T, T⁻¹]` of `χ` into the constant Laurent polynomials. In other words, the `𝔾_m`-orbit of `z` is constant. This is the characterization `mem_centralizer_iff` of `Langlands.GroupScheme.Dynamic.Representability`, rewritten coefficientwise.

**Cocycle identity.** `leviComm_mul`: `[uv, z] = v⁻¹ [u, z] v · [v, z]`. `map_leviComm` and `leviComm_congr` record that commutators commute with change of test algebra and depend only on the points involved.

**Triangularity.** Suppose that `y : Fin n → B ⧸ unipotentIdeal χ` are coordinates on `U_G(χ)`: `MvPolynomial.aeval y` is bijective, and `y j` is homogeneous of degree `d j > 0` for the grading induced by `χ`. Write `u_j` for the `y j`-coordinate of `u`.

- `coord_leviComm_eq_zero`: if `u_j = 0` whenever `d j ≤ i`, the same holds for `[u, z]`.
- `coord_leviComm_leadDual`: for such `u`, let `leadDual hbij d i u` be the point over the dual numbers `A[ε]` whose coordinates are `ε u_j` if `d j = i + 1` and `0` otherwise (`coord_leadDual`). Its commutator with `z`, pushed to `A[ε]`, has `ε` times the coordinates of `[u, z]` in all degrees `≤ i + 1`. So in these degrees `[u, z]` depends only on the degree-`(i + 1)` coordinates of `u`, and depends on them linearly.
- `coord_leviComm_mul`: if `v_j = 0` whenever `d j ≤ i`, then `[uv, z]_k = [u, z]_k + [v, z]_k` for all `k` with `d k ≤ i + 1`.

The first two are the two halves of `coord_dual_commutator` (`Langlands.GroupScheme.Dynamic.UnipotentTriangularCoordinates`), which applies because the `𝔾_m`-orbit of `z` is constant. The third combines the cocycle identity with the facts from that module that multiplication and conjugation by a point vanishing in degrees `≤ i` act on coordinates of degree `≤ i + 1` by addition and trivially (`coord_mul_eq_add_of_vanish`, `coord_conj_eq_of_vanish`).

**Polynomiality.** `exists_poly_leviComm`: let `z` be a point of `Z_G(χ)` over the dual numbers `A[ε]`, and let `u` range over the points of `U_G(χ)` over `A`, viewed over `A[ε]`. Then the `ε`-parts of the coordinates of `[u, z]` are given by fixed polynomials `Q k` over `A` in the coordinates of `u`. The proof evaluates at the universal point `univPoint hbij A` of `U_G(χ)` over `MvPolynomial (Fin n) A`, whose coordinates are the variables (`coord_univPoint`). Every point `u` over `A` is the specialization of the universal point along evaluation at its coordinates (`map_coordEval_univPoint`). Commutators commute with this specialization, and the dual-number functor `dualMap` makes this work over `A[ε]`.

**Source and provenance.** The dynamic subgroups `P_G(χ)`, `U_G(χ)` and `Z_G(χ)`, and the fact that `Z_G(χ)` normalizes `U_G(χ)`, are from Conrad–Gabber–Prasad, *Pseudo-reductive Groups*, second edition (2015), §2.1. The triangularity statements are an internal derivation. They express that conjugation by `Z_G(χ)` preserves the filtration of `U_G(χ)` by `𝔾_m`-weights, and that on each graded piece it acts linearly. The module proves this over an arbitrary base ring with graded polynomial coordinates. It truncates the `𝔾_m`-orbit of a point over `A[T, T⁻¹]` to `A[X] ⧸ (X^{s+1})`, and it uses no Lie algebra filtration.
