# Shifting the parameter of a flat family by a Gram product

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`), on `GL_{n+1}(ℂ)`.

## The Gram product

`shiftFn g = ∏_{i ≤ n} G_i(g, ḡ)`, where `G_i(x, y) = ComplexGramFormula.gram i x y` is the
polarized Gram determinant of the rows `i, …, n` (Library `Langlands.Archimedean.ComplexGramFormula`).
So `G_i(g, ḡ)` is the Gram determinant of the last `n + 1 - i` rows of `g`.

`shiftFn_iwasawa`: `shiftFn (diag(a) u κ) = ∏_l (|a_l|²)^{l+1}` for `u` upper unipotent and
`κ ∈ U(n+1)`. Library `gram_mul_conj` gives `G_i(bκ, conj(bκ)) = |∏_{l ≥ i} b_ll|²`, and each
index `l` lies in `l + 1` of the ranges `l ≥ i` (`card_filter_le`).

## The flat shift

`shiftVec m` is the vector `Δ` with `Δ_l = m (l + 1)`.

`flat_shift`: for a flat family `F` (`IsKPComplexFlatFamily k F`), `m : ℕ`, `s` and `x`,

`F s x = shiftFn x ^ m · F (s - Δ) x`.

Both `F s` and `F (s - Δ)` are compact sections of the same profile on `U(n+1)`, by flatness and
`compactSection_profile`. At `x = diag(a) u κ` their radial factors differ by
`∏_l (|a_l|²)^{m(l+1)} = shiftFn(x)^m`, by `compactSection_iwasawa` and `shiftFn_iwasawa`. The
parameter `s - Δ` is more dominant than `s`: `Re((s-Δ)_i - (s-Δ)_{i+1}) = Re(s_i - s_{i+1}) + m`.

## The Gram product on the open cell is a polynomial

- `map_gram`: a ring homomorphism commutes with `gram`.
- `wlMat n` is the matrix of `w₀ = weylLong (n+1) ℂ`, which is real (`wlMat_map_conj`).
- `shiftPoly n = ∏_i G_i(constMat w₀ · nHat false, constMat w₀ · nHat true)`, computed in the ring
  of functions of the coordinates. `shiftPoly_apply`: `shiftPoly n x = shiftFn (w₀ n(x))`, by
  evaluation at `x` (`evalMat_nHat_false`, `evalMat_nHat_true`).
- `EntryIn W A`: all entries of `A` have weight at most `W`. `entryIn_constMat`, `entryIn_nHat`,
  `EntryIn.mul`, `EntryIn.transpose` and `entryIn_paddedGram` bound the entries.
  `prod_mem_wS` and `det_mem_wS` bound products and determinants (Leibniz formula).
- `shiftPoly_mem`, `shiftPoly_pow_mem`: `shiftPoly n` and its powers are polynomial functions
  (`polySpace`).

`nPic_flat_shift`: `nPic (F s) x = (shiftPoly n ^ m) x · nPic (F (s - Δ)) x`.
