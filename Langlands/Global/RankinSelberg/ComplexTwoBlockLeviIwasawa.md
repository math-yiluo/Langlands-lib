# Block Iwasawa coordinates on `GL_N(ℂ)`

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockLeviIwasawa`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockLeviIwasawa`. It states no `Prop`-valued
statement. Throughout `N = r + t + 2` and `P = MU` is the upper parabolic `blockShape r t` with
blocks of sizes `r + 1` and `t + 1`.

## Levi and block elements

- `leviOf x y` is the Levi element with blocks `x ∈ GL_(r+1)(ℂ)`, `y ∈ GL_(t+1)(ℂ)`; `leviOf_levi`,
  `leviOf_mul`, `leviOf_inv`, `leviOf_one` and the block formula `leviOf_submatrix`.
- `diagU x y ∈ U(N)` is `diag(x, y)` for unitary `x`, `y`, with `toUnits_diagU`, `diagU_mul`,
  `diagU_one`, `diagU_submatrix`.
- `join a b` is the vector on `Fin N` with blocks `a`, `b`; `diagonalUnits_join` and
  `phaseMatrix_join` identify the diagonal torus element and the phase matrix of `join a b` with the
  block elements of `a` and `b`.
- `leviOf_mem_upperUnipotent`: block diagonal elements with upper unipotent blocks are upper
  unipotent; `mem_upperUnipotent_of_mem_unipotentSubgroup`: so are the elements of the unipotent
  radical of `P`.

## The unitary Iwasawa factor

`phaseOrthPart g = κ̂(g)` is the unitary factor of the Iwasawa decomposition
`g = diag(a) u κ` normalized by `κ̂(diag(a) u k) = diag(a/|a|) k`
(`ComplexPrincipalSeriesExtension.phaseOrthPart_iwasawa`). This module proves
`κ̂(g k) = κ̂(g) k` for unitary `k` (`phaseOrthPart_mul_unitary`), `κ̂(v g) = κ̂(g)` for upper
unipotent `v` (`phaseOrthPart_upper_mul`), and
`κ̂(diag(m₁, m₂) k) = diag(κ̂(m₁), κ̂(m₂)) k` (`phaseOrthPart_leviEmbedding_mul`), by writing each
block in Iwasawa form (`exists_iwasawa_toUnits`, `phaseOrthPart_iwasawa_toUnits`).

## The upper triangular factor and its Levi part

`borelPart g = g κ̂(g)⁻¹` is upper triangular (`borelPart_isUpperTriangular`), hence lies in `P`,
and `leviPart g` is its Levi projection `m(g)`. Then `m(g k) = m(g)` (`leviPart_mul_unitary`),
`m(v g) = m(g)` for `v` in the unipotent radical (`leviPart_unipotent_mul`),
`m(diag(m₁, m₂) k) = (m₁ κ̂(m₁)⁻¹, m₂ κ̂(m₂)⁻¹)` (`leviPart_leviEmbedding_mul`), and the modulus
`δ_P` is unchanged by unitary right factors of the blocks (`leviModulus_mul_unitary`,
`leviModulus_leviPart_leviEmbedding_mul`). `exists_borelPart_eq` writes `b(g) = v · m(g)` with `v`
in the unipotent radical.

`heightPower_eq_leviPart`: Shahidi's parabolic height power `H(g)^s = heightPower ℂ r t s g` is
`exp((s/N) log δ_P(m(g)))`. This is
`LocalJacquet.heightPower_mul` applied to the factorization `g = b(g) κ̂(g)`.

These are direct computations with the Iwasawa decomposition; no literature result is formalized.
