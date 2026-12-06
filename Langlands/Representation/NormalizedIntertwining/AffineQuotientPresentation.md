# Quotients of presentations along affine parameter maps

The module `Langlands.Representation.NormalizedIntertwining.AffineQuotientPresentation`
divides a rational presentation (`RationalFamily`, module `Basic`) by a regular factor of its
denominator that also divides its numerator. Here the parameter maps
`θ(t)_i = c_i + ∑_k n_{ik} t_k` and `θ'` are affine with integer linear coefficients
`n_{ik} ∈ ℤ` and arbitrary complex constant terms `c_i`. The segment parameters of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989), §§I.8 and I.11, have
this form: their linear parts have integer coefficients, and their constant terms contain
the segment offsets, which may be half-integers. The module extends to several variables the one-variable
construction of `AdjacentSliceCancellation`. The density arguments there use the topology of
the character line. Here they use the density, in the complex parameters, of the points where
a regular function does not vanish.

## Comparison through compact charts

- `parameterChartRetraction π` is a left inverse of the compact restriction
  `I(π, 0) → CompactChart`. By `parameterChartRetraction_apply`, it sends the restriction of
  `f ∈ I(π, s)` to the extension of `f` to the parameter `0` (`extendParameterEquiv`).
- `eq_of_regularEval_smul_eq_of_charts`: let `α(t)`, `β(t) : I(π, θ t) → I(π', θ' t)` be two
  families of linear maps. Suppose they act on compact restrictions through chart families
  `Cα(χ_t)`, `Cβ(χ_t)` that are polynomial operator families of the character. If
  `d(χ_t) α(t) = d(χ_t) β(t)` for all `t`, where `d` is a regular function with a nonzero
  value, then `α(t) = β(t)` for all `t`. The proof fixes `f ∈ I(π, θ t)`, which has the same
  compact restriction `v` as its extensions to all parameters. It applies
  `polynomial_eq_of_parameter_smul_eq` to `χ ↦ Cα(χ)v` and `χ ↦ Cβ(χ)v`, and then uses that
  compact restriction is injective.
- `compactChartTranslation_affine_parameterPoint`: the right translation by `g` on the compact
  chart, evaluated at the character `affineCharacterMap T c n χ_t`, is the action of `g` on
  `I(π, θ t)`. This is the Library's `compactChartTranslation_parameterPoint`, combined with
  `affineCharacterMap_parameterPoint`.

## The quotient

- `RationalFamily.fixedNumerator P χ` is the chart numerator of `P`, carried to the induced
  spaces at parameter zero. By `fixedNumerator_polynomial` it is a polynomial operator family.
  `fixedNumerator_parameterPoint` shows that at `χ_t` it is the numerator `P.num t`,
  conjugated by extension of parameters.
- From a family `A(χ) : I(π, 0) → I(π', 0)` the module builds the chart family
  `chartFromFixed A` and the maps
  `numFromFixed A s t z : I(π, s) → I(π', t)`, which are `A(χ_z)` conjugated by extension of
  parameters. `numFromFixed_chart` gives their compact charts. If the fixed numerator of `P`
  is `d · A`, then `numFromFixed_cleared` shows `P.num z = d(χ_z) · numFromFixed A (θ z) (θ' z) z`.
- `numFromFixed_commutes`: assume that `A` is a polynomial operator family, that `θ`, `θ'`
  are affine with integer linear coefficients and complex constant terms, that the fixed
  numerator satisfies `P.fixedNumerator χ = d(χ) · A(χ)` for every character `χ` (`hdiv`),
  and that the regular function `d` has a nonzero value `d(χ_t) ≠ 0` at some `t` (`hd`).
  Then `numFromFixed A (θ z) (θ' z) z` intertwines the actions of `GL_N(F)` at every `z`,
  including the zeros of `d`. Without `hd` the conclusion can fail: if `d = 0` and the
  numerator of `P` is zero, the identity `P.fixedNumerator = d · A` holds for every `A`. Write `L(t)` for this map and `g·` for
  the action of `g`. The families `L(t)(g · )` and `g · L(t)` have the polynomial charts
  `chartFromFixed A ∘ D` and `E ∘ chartFromFixed A`. Here `D` and `E` are the compact chart
  translations pulled back along `affineCharacterMap`, which are polynomial by
  `isPolynomialOperatorOn_matrixAffinePullback`. After multiplication by `d(χ_t)` both
  families become `P.num t` composed with the action of `g` (by `hdiv` and
  `numFromFixed_cleared`), which agree because `P.num t` intertwines. So
  `eq_of_regularEval_smul_eq_of_charts` applies; its hypothesis that `d` has a nonzero value
  is `hd`.
- `RationalFamily.exists_quotient`: let `P.den = d · b₀`, and let the fixed numerator be
  `d · A` with `A` polynomial. Then there is a presentation `Q` with denominator `b₀` and
  `P.num z = d(χ_z) · Q.num z` for all `z`. Its chart numerator is `chartFromFixed A`, and its
  numerators are the intertwining maps `numFromFixed A`.

## Restricted presentations

- `isRestrictionOf_of_smul`: let `θ₀` be affine with integer linear coefficients and complex
  constant terms, and let `Q`
  restrict the presentation `P₀` along `θ₀` (`IsRestrictionOf`). If `Q.den = d · Q'.den` and
  `Q.num = d · Q'.num`, then `Q'` also restricts `P₀` along `θ₀`. Continuity of `θ₀` and the
  density condition depend only on `P₀` and `θ₀`. The cleared identity
  `P₀.den(θ₀ t) Q'.num t = Q'.den(t) P₀.num(θ₀ t)` holds after multiplication by `d(χ_t)`,
  by the cleared identity for `Q`. Both sides have polynomial charts: the chart numerator of
  `P₀` is pulled back along `affineCharacterMap`, and the denominators are regular scalars
  (`IsPolynomialOperatorOn.regular_smul`). So `eq_of_regularEval_smul_eq_of_charts` removes
  the factor `d`.
