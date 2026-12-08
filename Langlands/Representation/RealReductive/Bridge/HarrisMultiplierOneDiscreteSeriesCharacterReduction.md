# Harish-Chandra's character formula on the multiplier-one Harris group from regularity and the compact Cartan formula

The module proves `harrisMultiplierOneDiscreteSeriesCharacterReduction :
HarrisMultiplierOneDiscreteSeriesCharacterReductionStatement D C`, that is

`HarrisMultiplierOneRegularCharacterStatement D C →
HarrisMultiplierOneCompactCartanCharacterStatement D C →
HarrisMultiplierOneDiscreteSeriesCharacterStatement D C`

for every Harris similitude datum `D` and signature charts `C`. The first premise is
Harish-Chandra's regularity theorem on `H = ker ν`; it supplies the regular character
function `Ψ`. The second is Harish-Chandra's character formula on the compact Cartan
subgroup in his own normalization; it supplies the parameter `λ` and the values of every
regular character function at the regular diagonal elements. The proof translates that
normalization into the one of the conclusion. It is elementary algebra and uses no other
property of the representations.

## The translation

Write `ρ_ℤ = (n - 1 - c)_c` in each block. In the second premise
`λ_{τ, c} = m_{τ, c} + (n - 1)/2 - c` with `m` integral, so `b = λ + (n - 1)/2`, that is
`b_{τ, c} = m_{τ, c} + n - 1 - c`, is an integral weight with distinct entries in each block.

- *Sorting.* `exists_perm_strictAnti_comp` (with `Tuple.sort`) gives in every block a
  permutation `σ_τ` with `λ_τ ∘ σ_τ` strictly decreasing, so
  `λ_{τ, σ j} < λ_{τ, σ i} ↔ i < j`. The conclusion's permutation is `e_τ = σ_τ⁻¹` and its
  weight is `ℓ_{τ, i} = b_{τ, σ_τ i}`, strictly decreasing. If `λ_{τ, s c}` is
  `ν τ c + c - (n - 1)/2`, then `ℓ_{τ, e_τ (s c)} = b_{τ, s c} = ν τ c + c`.
- *Half-sum.* `harrisPositiveHalfSum_apply_perm`: the half-sum of the roots positive on `λ`
  has coordinate `(n - 1)/2 - i` at `σ_τ i`. After reindexing by `σ_τ` the positive roots
  are the upper-triangular ones, and `sum_sum_ite_lt_indicator` counts
  `#{j | i < j} - #{j | j < i} = (n - 1 - i) - i`.
- *Denominator.* `prod_ite_lt_one_sub_div_mul_zpow`: for nonzero `y`,
  `∏_{i < j} (1 - y_j / y_i) · ∏_i y_i ^ (n - 1 - i) = ∏_{i < j} (y_i - y_j)`. With
  `y = d_τ ∘ σ_τ` and the character `M = ∏_{τ, i} d_{τ, σ i} ^ (n - 1 - i)`, the product over
  the positive roots times `M` is the Weyl denominator of `d ∘ σ`, which is
  `sgn(σ) · harrisWeylDenominator d` by `harrisWeylDenominator_perm`.
- *Numerator.* At the coordinate `σ_τ i`, the exponent `λ_{k⁻¹ c} - δ_c` of `ξ_{kλ - δ}` is
  the integer `b_{k⁻¹ c} - (n - 1 - i)`, so `ξ_{kλ - δ}(d)` is
  `∏_{τ, c} d_{τ, k c} ^ {b_{τ, c}}` divided by `M`. Summing over the signature subgroup
  with `k ↦ k⁻¹` (which preserves `harrisWeylSign`) gives the alternant
  `harrisSignatureWeylAlternant` of the monomial `∏_{τ, i} y_{τ, σ i} ^ {ℓ_{τ, i}}`.
- *Sign.* `sgn(σ⁻¹) = sgn(σ)` (`harrisWeylSign_symm`) and `sgn(σ)² = 1`
  (`harrisWeylSign_mul_self`) move the factor `sgn(σ)` from the denominator to the front.

`harrisCompactCartanCharacter_eq_alternant_div` assembles these identities for any finite
index type, signature subgroup and diagonal tuple with nonzero distinct entries in each
block. The main theorem applies it to the diagonal entries `d`, with the regular character
function `Ψ` given by the first premise (with the unitarity on `G₁` that comes with the
discrete series), and multiplies by the sign `(-1)^(n-1)`.

## Sources

The premises state Harish-Chandra's regularity theorem (Knapp, *Representation theory of
semisimple groups* (1986), Theorem 10.36, p. 372) and his character formula on a compact
Cartan subgroup (Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta
Math. 116 (1966), §41, Theorem 16, p. 96; Knapp (1986), Theorem 12.7, p. 436). The
normalizations translated here are those of the pages of the two premises and of
`HarrisMultiplierOneDiscreteSeriesCharacterStatement`.
