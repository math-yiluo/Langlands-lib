# Smoothness of the block Iwasawa coordinates of `GL_N(ℂ)`

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockSmooth`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockSmooth`. It states no `Prop`-valued statement.
Smoothness is for the real structure of the space of complex matrices, with the matrix norm of
`Matrix.Norms.Operator` used by the Library's smoothness lemmas.

- `contDiffOn_matrix_of_entries`: a matrix-valued map is smooth when its entries are (through the
  linear equivalence `Matrix.ofLinearEquiv` with the product space).
- `gramExpression_zero`, `contDiffOn_phaseOrth`: the entries of the unitary Iwasawa factor
  `phaseOrth y` are the Gram expressions of exponent `0` of the coordinate polynomials, hence smooth
  on the invertible matrices (`ComplexPrincipalSeriesExtension.contDiffOn_gramExpression`).
- `borelMatrix y = y · (phaseOrth y)*` and its diagonal blocks `leviMatrix₁`, `leviMatrix₂` are
  smooth on the invertible matrices and restrict on `GL_N(ℂ)` to the blocks of the Levi part
  `leviPart g` (`borelMatrix_val`, `leviMatrix₁_val`, `leviMatrix₂_val`, `isUnit_leviMatrix₁`).
- `contDiffOn_first`, `contDiffOn_second`, `first_val`, `second_val`: a smooth function of a block of
  `m(g)` is the restriction of a smooth function on the invertible matrices
  (`contDiffOn_unitsExtension`).
- `sqrtModulusMatrix y = ‖det m₁‖^(t+1) / ‖det m₂‖^(r+1)`, smooth on the invertible matrices
  (`contDiffOn_sqrtModulusMatrix`, using smoothness of the norm away from `0`), equals
  `δ_P(m(g))^(1/2)` on `GL_N(ℂ)` (`sqrt_leviModulus`, `sqrt_leviModulus_leviPart`).
- `extension_zero`, `exists_contDiffOn_profile`: a continuous `U(n)`-finite function `ψ` is a
  polynomial in the entries and their conjugates (`UnitaryFinitePolynomial`), so `g ↦ ψ(κ̂(g))` is
  the extension of exponent `0` of `ψ`, a smooth Gram expression. `finiteDimensional_leftTranslate`:
  left translates of `U(n)`-finite functions are `U(n)`-finite.

These are internal lemmas; no literature result is formalized.
