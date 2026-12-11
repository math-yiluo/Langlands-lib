# The local Jacquet integrals of the rank-two Whittaker calculation at the places of `S`

`jacquetIntegral_of_mem` evaluates the local integral at a place `v ∈ S`. Suppose the level ideal at `v` is the lattice of order `e`, every element `1 + x` with `x` in it is an `n`-th power, `h` lies over `diag(t₀, t₁)` with `ord(t₀ / t₁) = l`, and `g = η · w₀ h w₀⁻¹` lies over the diagonal torus. Under the support condition `F_v ⊆ B̃ L_v^* w₀`, the value `F_v(w₀) = 1` and the Kubota condition, the local integral is the local weight of `g` times the integral of `ψ_v(-x)` over the lattice of order `e + l`. This is Lemma II.3.4 a) of Kazhdan–Patterson. The proof moves `h` to the left with `jacquet_integrand_eq` and evaluates the section with `section_weyl_upper_of_mem`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
