# Polynomial matrices on the coordinates of the upper unipotent group

Internal bookkeeping for the proof of `KPComplexJacquetContinuationSeminormBoundStatement`
(module `KPComplexJacquetContinuationSeminormBound`); the definitions are elementary.

## Coordinates and weights

The Jacquet integral of `KPComplexJacquetFunctionalEquationStatement` integrates over the
coordinates of `N = N*(w₀)`, indexed by the inversion roots of the reversal `Fin.revPerm`.

- `Coord r` is that index type; `isInversionRoot_revPerm_iff` identifies its elements with the
  pairs `(i, j)` with `i < j`, and `coordAt i j h` is the coordinate at such a pair.
- `coordHt p = j - i` is the height of the coordinate at `(i, j)` (`coordHt_coordAt`).
- `PolyFun r` is the ring of functions `(Coord r → ℂ) → ℂ`, and `wS r W` the weight space
  `weightSpace coordHt W` of the module `KPComplexJacquetWeightedPolynomials` for this height.

## Weighted matrices

`IsWMat δ A` says that the entry of the matrix `A` of functions at `(a, b)` lies in
`wS r (b - a + δ)`. Such matrices are closed under the operations used later:
`IsWMat.mono`, `add`, `sub`, `smul`, `sum`, `mul` (the shifts add: `IsWMat (δ + δ')` for a
product, because the heights along a path `a → j → b` add up to `b - a`), and `pow` for
`IsWMat 0`. `IsWMat.apply_eq_zero`: entries with `b - a + δ < 0` vanish.

`constMat X` is the matrix of constant functions with values `X`; `constMat_mul`, `constMat_add`.
`isWMat_constMat`: a constant matrix is `IsWMat δ` when its entries with `b - a + δ < 0` vanish;
`isWMat_one`.

## The coordinate matrix and its inverse

- `nHat ε` is the upper unipotent matrix of functions whose entry at `(i, j)`, `i < j`, is the
  coordinate function at `(i, j)` (conjugated when `ε = true`); `isWMat_nHat`: it is `IsWMat 0`.
- `nStrict ε = 1 - nHat ε` is strictly upper triangular, hence nilpotent
  (`nStrict_pow_card`: its `r`-th power is `0`), and `nInv ε = ∑_{m < r} nStrict ε ^ m` is the
  inverse of `nHat ε` (`nHat_mul_nInv`, `nInv_mul_nHat`, the finite geometric series);
  `isWMat_nInv`: it is `IsWMat 0`.

## Evaluation

`evalMat x` evaluates a matrix of functions at the point `x`; it is a ring homomorphism.
`unipMat x` is the matrix of the upper unipotent element with coordinates `x`
(`unipMat_apply` gives its entries). `evalMat_nHat_false` and `evalMat_nHat_true`: `nHat` evaluates
to `unipMat x` and to its entrywise conjugate.
