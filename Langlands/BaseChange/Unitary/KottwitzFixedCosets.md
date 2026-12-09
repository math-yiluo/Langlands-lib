# Descent of fixed cosets

`fixedCosets_eq_range` proves the fixed-coset assertion for one automorphism `τ`. If `xL` is fixed, then `k = x⁻¹ τ(x)` belongs to `L`. Surjectivity of the Lang map gives `y ∈ L` with `y⁻¹ τ(y) = k`. The representative `xy⁻¹` is fixed because `τ(x) = xy⁻¹ τ(y)`. Conversely a coset with a fixed representative is fixed. The proof uses the equality criterion for left cosets in both directions. `fixedCosets_eq` applies this result to `σ` and `σ^l`, respectively using (b) and (c) in item U3.

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986), 237–250, §1, printed p. 240, the fixed-point sets on `X_L`. Literature ID `kottwitz-1986-base-change-unit-elements`, SHA-256 `c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`. [Numdam](https://www.numdam.org/item/CM_1986__60_2_237_0/)
