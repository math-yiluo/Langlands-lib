# The coefficient of a modulus in the Euler expansion of the rank-two Whittaker terms

For a modulus `c` of the Gauss sum series, this module computes the archimedean weight of the translate `γ_c` times the product over the finite places of its pieces in the degrees given by the divisor of `c`. This is the term-by-term identification in the proof of Theorem II.3.3 of Kazhdan–Patterson (pp. 138–140).

- `weight_one`, `weight_inv_of_mem`, `diagLift_npow_mem_localTorus` and `weight_inl_mul_diagLift_inv`: the local weight of `ζ f_v(c)⁻¹` when `c` is an `n`-th power at `v`.
- `localPiece_of_mem`: at `v ∈ S`, if the Jacquet factor is the local weight of `g_v` times the integral of `ψ_v(-x)` over the lattice of order `e + l`, on which `ψ_v` is trivial, and `g_v = ζ f_v(c)⁻¹`, then the piece is `ε(ζ) (ω_* μ)_v(f_v(c))⁻¹ vol(𝔭^{e+l})`.
- `vol μ v m` is the volume of the lattice of order `m` at `v`. `vol_eq` gives `vol(𝔭^m) = q_v^{-m} vol(𝒪_v)`, and `valuation_ratio_eq` the valuation of `X`.
- `localPiece_modulusDivisor`: the piece at `v` in the degree `ord_v(c)` (zero on `S`) is `ε(ζ_v)` times `(ω_* μ)_v(f_v(c))⁻¹ vol(𝔭^{e_v+l_v})` on `S`, and times `vol(𝔭^{l_v})` and the local Gauss sum (when `ord_v(c) > 0`) outside `S`.
- `norm_algebraMap_ratio`, `norm_algebraMap_infinite` and `finite_mulSupport_norm_ratio`: absolute values of `X` at the finite and infinite places.
- `finprod_vol_mul_infinite`: if `vol(𝒪_v) = 1` outside `S`, the product over the finite places of `vol(𝔭^{e_v+l_v})` (with `e_v = 0` outside `S`) times `∏_w |X|_w` is `∏_{v ∈ S} q_v^{-e_v} vol(𝒪_v)`, by the product formula.
- `infWeight_translate_mul`: the archimedean weight of `γ_c` times that of the Weyl conjugate of `t` is `∏_w ε(ζ_w) (ω_* μ)_w(f_w(c))⁻¹`.
- `finprod_ε_left`: the coefficients of an element of the kernel of the covering map have total `ε`-value one.
- `coefficient_identity`: the archimedean weight of `γ_c` times the product of the pieces of `γ_c` in the degrees of `c` is `∏_{v ∈ S} q_v^{-e_v} vol(𝒪_v) · W⁻¹ · g(c) φ(c)`, where `g(c)` is the Gauss sum `gaussProd` for `ε⁻¹` and `W` is the archimedean weight of the Weyl conjugate of `t` times `∏_w |X|_w`. The `ε`-values cancel by `finprod_ε_left`, and the local weights at `S` and infinity combine to `φ(c)` by `onDiagonal_eq_prod_weight`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
