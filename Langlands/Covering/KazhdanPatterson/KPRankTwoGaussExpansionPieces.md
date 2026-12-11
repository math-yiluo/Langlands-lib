# The local pieces of the Euler expansion of the rank-two Whittaker terms

The local factor of a term at a finite place is a sum of pieces indexed by a degree `k`. Theorem II.3.3 of Kazhdan–Patterson is an Euler expansion in these degrees.

- `gElt γ v` is `g_v = y(γ)_v · w₀ y(t)_v w₀⁻¹`. `rElt t v` is `t₁ / t₀` in the completion at `v`, and `lElt t v` is the order of `X = t₀ / t₁` at `v`. `rElt_eq` and `ord_rElt` express them through the local units.
- `localPiece γ v k`: at a place of `S`, the whole Jacquet factor in degree zero and zero in other degrees. Outside `S`, the `shellPiece` of the shell decomposition: the lattice term in degree zero and the shell of order `ord X - k` in degree `k ≥ 1`.
- `shellPiece_const_mul` and `localPiece_mul`: the pieces transform by the scale factor under right translation by the rational torus.
- `jacquetFactor_eq_tsum_localPiece`: outside `S`, the Jacquet factor is the sum of its pieces over all degrees, by `jacquetIntegral_eq_tsum`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
