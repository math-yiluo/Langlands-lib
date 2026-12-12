# Weights and compact actions for the regular unitary representations of `GL_n(ℂ)`

Module: `Langlands.Representation.RealReductive.ComplexRegularUnitaryWeights`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

## Results

* `complexCompactAction_gkLie`: the complexified compact action of the Library's
  `ComplexLanglandsLowestKTypeStatement`, on the `U(n)`-finite vectors of `P`, is
  `complexCompactAction (gkLie P) Z = P.lie (Z, -Zᵀ)`. Here `(Z, -Zᵀ)` is the Library's
  `compactPair Z` of `ComplexDiracBoundStatement`.
  * `complexification_add_I_smul` computes the action entrywise. With
    `X = (Z - Zᴴ)/2` and `Y = (Z + Zᴴ)/(2i)`, one has `X + iY = Z` and `X̄ + iȲ = -Zᵀ`.
* `lie_compactPair_mem_orbitSpan`: the span of the `U(n)`-orbit of a `U(n)`-finite vector is
  stable under `P.lie (Z, -Zᵀ)`.
  * For skew-Hermitian `Y`, `gkLie P (1 ⊗ Y)` is the derivative of `t ↦ P(exp tY)` along the
    orbit span, which is finite-dimensional (`mem_of_hasDerivAt`).
  * `(Z, -Zᵀ)` is a complex combination of two such elements.
* `regularWeight κ = λ`: `λ_i = -κ(n - 1 - i) + ρ_i`, with `ρ_i = (n - 1)/2 - i`.
* `sub_le_of_strictAnti`, `two_mul_sub_le_regularWeight`: for strictly decreasing integral
  `κ`, `λ_i - λ_j ≥ 2 (j - i)` for `i < j`.
* `regularWeight_rev`: `λ_{n-1-p} = -(κ_p + ρ_p)`.
* `sum_lt_sub_real`, `casimirValue_eq`: `casimirValue μ = ‖μ + ρ‖² - ‖ρ‖²`.
* `casimir_sum`: `2 (c₀ + c₁) + 4 ‖ρ‖² = ‖2λ‖²`, where `c_b` is the Casimir value of the factor
  `b` of the weight `(-w₀κ, κ)`.

## Provenance

The normalization of the Casimir operators follows A. Borel and N. Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed. (2000),
II.6.11, printed p. 46. The computations are derived.
