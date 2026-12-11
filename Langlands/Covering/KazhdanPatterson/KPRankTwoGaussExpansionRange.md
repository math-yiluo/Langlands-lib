# The terms of the rank-two Whittaker expression outside the translates of moduli

- `projection_gElt`: the element `g_v` of the term indexed by `γ` lies over `diag(γ₀ t₁, γ₁ t₀)`.
- `mem_localPowers_of_jacquetFactor_ne_zero`: at a place of `S`, if the Jacquet factor does not vanish, the first entry of this diagonal matrix is an `n`-th power at `v`. The local weight vanishes off the local inducing torus.
- `dvd_of_jacquetFactor_ne_zero`: outside `S`, if the Jacquet factor does not vanish, `n` divides the sum of the orders of the two diagonal entries.
- `mem_range_or_exists_jacquetFactor_eq_zero`: every rational diagonal tuple `γ` either lies in the class modulo `Q` of the translate of the selected modulus of a class, or has a vanishing Jacquet factor at some finite place. If all Jacquet factors are nonzero, put `δ₀ = γ₀ t₁` and `δ₁ = γ₁ t₀`, the entries of the diagonal matrix under `g_v`. With `exists_principalDivisor_eq`, choose `B ∈ Kˣ` whose divisor outside `S` is `|div δ₀|`, and put `c = δ₀⁻¹ Bⁿ`. Then `c` is an `S`-integer, it is an `n`-th power at the places of `S` by the first condition and at the infinite places because `K` is totally complex, so it is a modulus. Moreover `γ_c⁻¹ γ = (Bⁿ, δ₀ δ₁ B⁻ⁿ)` lies in `Q` by `mem_adelicTorus_of_local`, and `translate_inv_mul_mem` compares `γ_c` with the translate of the selected modulus of its class.

In the proof of Theorem II.3.3 this shows that the terms outside the image of `fibreMap` vanish.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
