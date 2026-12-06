# Composition of regular archimedean presentations

The module implements holomorphic composition in the cocycle of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1 (1). On p. 607
the authors write the cocycle with `N(τ, σπ, σs)` to the left of `N(σ, π, s)`,
the product being the operator of `τσ`, and at the start of p. 608 they deduce
regularity of a product from regularity of its factors. The module proves this
deduction conditionally on the cleared cocycle and on the existence of a
normalized presentation of the product.

## Declarations

- `MeromorphicFamily.compPermuted P Q hadm hPs hQs`: here `P` is a meromorphic
  presentation for `σ` on the blocks `π`, regular at `s`, and `Q` is a
  meromorphic presentation for `τ` on the permuted blocks `σπ`, regular at the
  permuted parameter `σs`. The intermediate blocks `σπ` are assumed admissible
  (`hadm`). The result is a meromorphic family for `τσ` on `π` with
  denominator `t ↦ P.den t · Q.den (σt)` and numerator at `t` the composite of
  `P.num t` followed by `Q.num (σt)`. Its denominator is nonzero at `s` by the
  two regularity hypotheses.
- `isNormalizedPresentation_of_cleared_eq`: assume the pair epsilon factors of
  the parameter system `S` for the character `a` are entire functions. If a
  family `P` has the same cleared values as a normalized presentation `R`, that
  is `R.den t • P.num t = P.den t • R.num t` for all `t`, then `P` is also a
  normalized presentation.
- `normalizedHolomorphicAt_mul`: assume the cleared cocycle
  `NormalizedCocycleFor F S`, entire pair epsilon factors for `S` and `a`,
  irreducible admissible initial blocks `π`, normalized holomorphy of `σ` at `s`
  on `π` and of `τ` at `σs` on `σπ`, and the existence of some normalized
  presentation of `τσ` on `π`. Then `τσ` is normalized holomorphic at `s`.

## Proofs

The two numerators compose as maps of Harish–Chandra modules. To obtain an
entire numerator on the full chart, project the input onto the image of the
compact restriction at exponent zero. This projection fixes every compact
restriction because `changeExponents` preserves the chart. Since the
intermediate blocks are admissible,
`MeromorphicFamily.exists_finiteDimensional_chartNumerator_range` shows that the
first chart numerator has finite-dimensional range as the parameter varies on
each fixed induced input, and
`MeromorphicFamily.differentiable_comp_chartNumerator` then makes the composite
chart entire at every input and evaluation point.

For `isNormalizedPresentation_of_cleared_eq`, multiply the normalization
identity of `R` by `P.den t` and use the cleared equality. On the open set
where `R.den` does not vanish the weighted numerators of `P` and of the
unnormalized comparison agree. The scalar weights in this identity are products
of `P.den`, the normalizing numerator, the comparison denominator and
`normalizingDenominator`; the last is entire because the epsilon factors are
entire, so all weighted compact chart evaluations are entire. The identity
principle extends the equality from the open set to all parameters.

For `normalizedHolomorphicAt_mul`, the admissibility in the irreducible
admissible hypothesis, transported to the permuted blocks, supplies `hadm` for
`compPermuted`, and the full hypothesis is used to invoke the cocycle. The
cleared cocycle compares the composite presentation with the assumed normalized
presentation of the product, and the previous theorem makes the composite a
normalized presentation. Its denominator is the product of the two regular
denominators at the respective parameters, so it is nonzero at `s`.
[Mœglin–Waldspurger, §I.1 (1)](https://www.numdam.org/articles/10.24033/asens.1595/)
