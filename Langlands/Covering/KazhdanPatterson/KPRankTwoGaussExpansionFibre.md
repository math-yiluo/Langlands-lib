# The local pieces of the rank-two Whittaker terms at the translates of a modulus

The proof of Theorem II.3.3 of Kazhdan–Patterson evaluates the terms of the Whittaker expression at the translates of the moduli of the Gauss sum series. This module sets up these translates and evaluates their pieces outside `S`.

- `ArithData D P` bundles the arithmetic data of §II.3: the character `ω` of the power center with `ω_*` extending it (`hle`, `hext`), the root-power Hecke character `χ` (`IsKPRootPowerHeckeCharacter D 0 ω 0 1 χ`), the character `φ` of the Gauss sum series with `IsRootPowerRelation φ χ`, and an absolute exponent `σφ > 1` of `φ`.
- `translate t c` is `γ_c = (c⁻¹ t₁⁻¹, c t₀⁻¹)` for a modulus `c`.
- `gElt_translate`: the local elements `g_v` of `γ_c` are, up to a central family of total coefficient one, the inverses of the local lifts `f_v(c)` of `diag(c, c⁻¹)`. This combines `exists_ker_diag` and `coverMap_diagFamily`.
- `projection_y` and `projection_inl_mul_diagLift_inv`: the rational lifts of diagonal matrices lie over the local images, and `ζ f_v(c)⁻¹` lies over `diag(c⁻¹, c)`.
- `jacquetFactor_translate_eq_tsum`: outside `S`, the Jacquet factor of a translate is the sum of its pieces. The summability of the shells is `summable_shell_norm_diagLift`.
- `rElt_eq_inv` and `lElt_eq`: `t₁ / t₀` is the inverse of `X = t₀ / t₁`, and `lElt t v` is the order of `X` at `v`.
- `localPiece_eq_gaussLocalK`: at `v ∉ S`, if `g_v = ζ f_v(c)⁻¹` with `c` of order `j ≥ 1` and `X` of order `l ≥ 0`, the piece in degree `j` is `ε(ζ) vol(𝔭^l)` times the local Gauss sum `gaussLocalK` of `c` for `ε⁻¹` (`shell_eq_gaussLocalK`).
- `localPiece_zero_of_unit`: if `c` is a unit at `v ∉ S` and `X` is integral there, the piece in degree zero is `ε(ζ) vol(𝔭^l)`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
