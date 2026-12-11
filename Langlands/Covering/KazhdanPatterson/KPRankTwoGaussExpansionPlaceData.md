# The local Jacquet factors at the places of `S` and the levels for the expansion

- `jacquetFactor_of_mem_S`: under the support, normalization and Kubota conditions on the test sections at the places of `S`, the principal unit condition `1 + 𝔄 𝒪_v ⊆ (K_v^×)^n`, and the description of the level ideals as `𝔄 𝒪_v`, the Jacquet factor at `v ∈ S` of every term is the local weight of `g_v` times the integral of `ψ_v(-x)` over the lattice of order `e_v + ord_v(X)`. This is `jacquetIntegral_of_mem` with the lattice description `mem_idealAt_iff_lattice`; it is Lemma II.3.4 a) of Kazhdan–Patterson.
- `algebraMap_integer_mem`: integers of `K` are integral at every finite place.
- `u_mem_localLevel`: for `a ∈ 𝔄` and `z ∈ 𝒪_v`, the unipotent element `u_v(a z)` lies in the local level: in the Kubota level at a place of `S` (by the Kubota condition), and in the lifted integral level outside `S` (by `eq_upperHom` and `localUpper_mem_liftedLevel`).

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
