# Upper unipotent ternary matrices in block coordinates

Lean module: `Langlands.GroupScheme.TernaryUpperUnipotent`, namespace
`Langlands.GroupScheme.SpecialLinear.TernaryPresentation`.

This module contains elementary identities in `SL₃(F)` over a field `F`. They are written in
the block embeddings `left`, `right : SL₂(F) → SL₃(F)` of
`SpecialLinearTernaryPresentation` and the binary upper unipotent `upper t = [[1, t], [0, 1]]`
(`BinaryPresentation.upper`).

## Declarations

- `upperTernary x z y`: the matrix `[[1, x, z], [0, 1, y], [0, 0, 1]]` in `SL₃(F)`.
  `coe_upperTernary` gives its underlying matrix.
- `upperTernary_eq_mul x z y`: the factorization
  `upperTernary x z y = left (upper x) · upperTernary 0 (z - x y) 0 · right (upper y)`.
- `upperTernary_corner t`: the corner matrix is a commutator,
  `upperTernary 0 t 0 = right (upper 1) · left (upper (-t)) · (right (upper 1))⁻¹ ·
  (left (upper (-t)))⁻¹`.
- `outer_upperTernary x z y`: the outer involution `outer` (`g ↦ J (g⁻¹)ᵀ J` with the
  antidiagonal `J`) maps `upperTernary x z y` to `upperTernary y (x y - z) x`.
- `map_upperTernary f x z y`: a ring homomorphism `f` acts entrywise,
  `SpecialLinearGroup.map f (upperTernary x z y) = upperTernary (f x) (f z) (f y)`.

The proofs compare matrix entries (`fin_cases`, `Matrix.mul_apply`, `Matrix.adjugate_fin_three`).
The commutator identity is proved in the equivalent form
`upperTernary 0 t 0 · left (upper (-t)) · right (upper 1) = right (upper 1) · left (upper (-t))`.

Write `x_α(x) = left (upper x)`, `x_β(y) = right (upper y)` and `x_{α+β}(z) = upperTernary 0 z 0`
for the root groups of type `A₂` in `SL₃`. Then the first two identities read
`upperTernary x z y = x_α(x) · x_{α+β}(z - x y) · x_β(y)` and
`x_{α+β}(t) = x_β(1) x_α(-t) x_β(1)⁻¹ x_α(-t)⁻¹`.
