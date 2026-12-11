# Splitting the layers of the strictly upper blocks

Let `C` be a similitude model over a field `F`, `M = ∏_w B_w` its coefficient algebra with
conjugation `m ↦ m̄` (`C.unitary.coefficientConjugation`), and `P` a standard Levi shape.

## Central coefficient matrices

- `coeffMatrix : M →+* R` sends `m` to the scalar matrix with entry `m_w` in each factor
  (`coeffMatrix_component`). These matrices multiply entrywise
  (`coeffMatrix_mul_entry`, `mul_coeffMatrix_entry`), are central (`coeffMatrix_commute`),
  preserve every support subspace (`coeffMatrix_mul_mem_supportSubmodule`), and satisfy
  `coeffMatrix(m)* = coeffMatrix(m̄)` (`adjoint_coeffMatrix`).
- `exists_skew_unit`: if some `a ∈ M` is not fixed by the conjugation, then there is a unit
  `e ∈ M` with `ē = -e`. Take `e = a - ā`; then `e²` is fixed, hence a scalar `t` by the
  axiom `fixedCoefficients`. If `t = 0` then every component of `e` squares to zero, so
  `e = 0` and `a = ā`; hence `t ≠ 0` and `e · (e t⁻¹) = 1`.

## The layers

From here `F` has characteristic zero and `e` is a unit with `ē = -e`. Write
`V_k = skewLayer P k` and `W_k = layerBlocks P k`.

- `layerBlocks_eq_skewLayer_sup`: `W_k = V_k + e V_k`. A matrix `Y ∈ W_k` is
  `½(Y - Y*) + e · (e⁻¹ · ½(Y + Y*))`; the first summand is skew-adjoint, and so is the
  second factor, because `e⁻¹` is central with `(e⁻¹)* = -e⁻¹`. Both lie in `W_k` because
  the adjoint involution preserves `W_k`.
- `disjoint_skewLayer_map`: `V_k ∩ e V_k = 0`. If `Y = e Z` with `Y` and `Z` skew-adjoint
  then `Y* = Z* ē = (-Z)(-e) = Y`, so `Y = -Y` and `Y = 0`.
- `det_restrict_layerBlocks`: if `R` is finite-dimensional over `F` and the `F`-linear map
  `f` commutes with multiplication by `e` and preserves `V_k` and `W_k`, then
  `det(f | W_k) = det(f | V_k)²` (by `det_restrict_sup_map` of the module
  `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting`).
- `upperBlocks_eq_bot_of_le`: there are no blocks at distance more than `n`.
- `det_restrict_upperBlocks`: if `f` preserves every `upperBlocks P k` and every `W_k`, then
  `det(f | upperBlocks P k) = ∏_{k ≤ j < n} det(f | W_j)`, by induction on `n - k` using the
  splitting `upperBlocks P k = W_k ⊕ upperBlocks P (k + 1)` and `det_restrict_sup`.
