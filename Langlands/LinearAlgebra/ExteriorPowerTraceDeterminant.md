# Alternating traces of exterior powers: proof

The module `Langlands.LinearAlgebra.ExteriorPowerTraceDeterminant` proves
`Langlands.LinearAlgebra.ExteriorPowerTraceDeterminantStatement` as the theorem
`Langlands.LinearAlgebra.exteriorPowerTraceDeterminant`: for a free module `M` of finite
rank `d` over a commutative ring `R` and `A : Module.End R M`,

```
∑_{i = 0}^{d} (-1)^i · tr(Λ^i A) = det(1 - A).
```

## Proof

The trivial ring is handled first: there every two elements are equal. Otherwise let `b` be
the basis `Module.finBasis R M`, indexed by `Fin d`, and `P` the matrix of `A` in `b`.

1. **Traces of exterior powers are sums of principal minors**
   (`trace_exteriorPower_map_eq_sum_minors`, for any basis indexed by `Fin d`). The trace of
   `Λ^k A` is computed in Mathlib's basis `Module.Basis.exteriorPower` of `⋀[R]^k M`, whose
   elements are the wedge products `b_{s_1} ∧ ⋯ ∧ b_{s_k}` over the `k`-element subsets
   `s = {s_1 < ⋯ < s_k}` of `Fin d`. Its coordinate at `s` is `exteriorPower.ιMultiDual`, and
   `exteriorPower.ιMultiDual_apply_ιMulti` evaluates it on
   `Λ^k A (b_{s_1} ∧ ⋯ ∧ b_{s_k}) = A b_{s_1} ∧ ⋯ ∧ A b_{s_k}` as the determinant of the
   `k × k` matrix `(b^*_{s_q}(A b_{s_p}))_{p,q}`, the transpose of the principal submatrix of
   `P` on `s`. Re-indexing by the order isomorphism `Finset.orderIsoOfFin` between `Fin k`
   and the subtype of `s` (`Matrix.det_submatrix_equiv_self`, `Matrix.det_transpose`) turns
   this into the principal minor `det (P.submatrix (↑) (↑))` on `s`, and the sum over the type
   `Set.powersetCard (Fin d) k` becomes the sum over `Finset.powersetCard k univ`
   (`Finset.sum_subtype`).
2. **The minors are the coefficients of `det(1 + X P)`.** Mathlib's
   `Matrix.coeff_det_one_add_X_smul_eq_sum_minors` says that the coefficient of `X^k` in
   `det(1 + X • P.map C)` is the sum of the principal `k × k` minors of `P`.
3. **Evaluation at `X = -1`.** `det(1 - A) = det(1 - P)` (`LinearMap.det_toMatrix`), and
   evaluation at `-1` is a ring homomorphism, so it commutes with the determinant
   (`RingHom.map_det`) and sends `1 + X • P.map C` to `1 - P`. The polynomial has degree at
   most `d` (`Polynomial.natDegree_det_X_add_C_le`), so its value at `-1` is
   `∑_{i < d + 1} coeff_i · (-1)^i` (`Polynomial.eval_eq_sum_range'`), which by steps 1 and 2
   is the alternating sum of the traces.

## Sources

The identity is classical; its role in representation theory, the character
`det(1 - k | V)` of the virtual representation `∑_i (-1)^i Λ^i V`, is explained in
`ExteriorPowerTraceDeterminantStatement.md`, with J.-P. Labesse, *Pseudo-coefficients très
cuspidaux et K-théorie*, Math. Ann. 291 (1991), 607–616, §1, p. 609. The proof follows no
printed source; it combines the Mathlib results named above.
