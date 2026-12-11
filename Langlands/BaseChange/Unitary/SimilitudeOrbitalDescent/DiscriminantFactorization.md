# Factorization of the relative discriminant over the layers of the radical

Let `C` be a similitude model over a field `F`, `P` a standard Levi shape and `x` a standard
Levi element with matrix `g`. The Library defines `C.relativeDiscriminantAbs P x` as the
square root of the normalized absolute value of the determinant over `F` of
`T = id - Ad(g⁻¹) ∘ offBlockProjection` on `R = ∏_w M_n(B_w)`, where `Ad(h) Y = h Y h⁻¹`
(`discOperator`, `relativeDiscriminantAbs_eq`). This module computes `det T` in terms of the
skew-adjoint layers `V_k = skewLayer P k`.

## The trace form

- `traceVector A = (tr A_w)_w ∈ M`, additive, `F`-semilinear through the scalars and
  invariant under `A B ↦ B A` (`traceVector_add`, `traceVector_smul`,
  `traceVector_mul_comm`).
- `traceForm A` is the scalar `s` with `scalar(s) = t + t̄` for `t = traceVector A`; it exists
  since `t + t̄` is fixed by the conjugation (`scalar_traceForm`), and it is unique since
  `scalar` is injective. `traceLinear` is the resulting `F`-linear form on `R`.
- `traceLinear_ne_zero`: if `traceVector A` is the coordinate idempotent `ε` at a factor `w`,
  then `traceLinear A ≠ 0` (for `F` of characteristic zero). Otherwise `ε̄ = -ε`, and
  `ε = ε² = (ε̄)² = ε̄ = -ε` forces `2 = 0` in `B_w`, which `two_ne_zero_component` excludes.
- `entryMatrix w i j b`: the matrix whose only nonzero entry is `b` at position `(i, j)` of
  the factor `w`, with its support (`entryMatrix_mem_supportSubmodule`) and the traces of
  its products (`traceVector_mul_entryMatrix`, `traceVector_entryMatrix_mul`).
- `tracePairing P`: the pairing `(A, B) ↦ traceLinear(A B)` between `lowerBlocks P` and
  `upperBlocks P 0`. It is nondegenerate on both sides
  (`tracePairing_left_nondegenerate`, `tracePairing_right_nondegenerate`): a nonzero entry
  `A_{w,i,j}` of a strictly lower matrix pairs to a nonzero value with
  `entryMatrix w j i A_{w,i,j}⁻¹`, which is strictly upper, and symmetrically.
- `tracePairing_conj`: `traceLinear(Ad(g⁻¹)A · B) = traceLinear(A · Ad(g)B)` by
  invariance of the trace under cyclic permutation.

## The factorization

- `layerConj P x k`: the restriction of `Ad(g)` to `V_k`. It preserves the layer because `g`
  is block diagonal, and skew-adjointness because `x` is a similitude
  (`conjLinear_mem_skewLayer`).
- `det_discOperator`: if `F` has characteristic zero, `R` is finite-dimensional over `F`, and
  some coefficient is not fixed by the conjugation, then
  `det T = (-1)^{dim U} ∏_{k < n} det(layerConj P x k)² · det(1 - layerConj P x⁻¹ k)⁴`,
  where `U = upperBlocks P 0`.

  The proof splits `R` as the direct sum of the block-diagonal part, on which `T` is the
  identity, and of `U` and `L = lowerBlocks P`, on which `T = 1 - Ad(g⁻¹)`. The trace
  pairing identifies `det(1 - Ad(g⁻¹) | L)` with `det(1 - Ad(g) | U)`
  (`det_eq_of_pairing`), and `1 - Ad(g) = -Ad(g) ∘ (1 - Ad(g⁻¹))`, so
  `det T = (-1)^{dim U} det(Ad(g) | U) · det(1 - Ad(g⁻¹) | U)²`. Finally `U` is the direct
  sum of the layers `W_k = layerBlocks P k` (`det_restrict_upperBlocks`), and
  `det(f | W_k) = det(f | V_k)²` for `f = Ad(g)` and `f = 1 - Ad(g⁻¹)`, which commute with
  the central unit `e` of `exists_skew_unit` (`det_restrict_layerBlocks`).

  Up to sign, `det T` is therefore the square of
  `∏_k det(Ad(g) | V_k) · det(1 - Ad(g⁻¹) | V_k)²`. In the descent of orbital integrals the
  first factor is the modulus of the parabolic subgroup at `x`, and the second factor is the
  Jacobian of `u ↦ x⁻¹ u⁻¹ x u` on the parabolic radical, computed layer by layer.
