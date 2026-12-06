# Restriction of rational families along affine parameter maps

The module `Langlands.Representation.NormalizedIntertwining.AffineRestriction` restricts the
rational presentations of `Langlands.NormalizedIntertwining.RationalFamily` (module `Basic`)
along affine parameter maps
`θ₀ : ℂ^κ → ℂ^ι`, `θ₀(t)_i = c_i + ∑_k n_{ik} t_k`, with complex constants `c_i` and integer
coefficients `n_{ik}`. Mœglin and Waldspurger restrict along maps of this form throughout
*Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989), §I: the parameter `λ(t)` of a segment
family (§I.8, printed p. 633), its Weyl translates, and the parameters `λ'(t) = w'⁻¹λ(t)` of
§I.11, all have coefficients `0` and `1`.

## Parameter characters

- `parameterCharacter_val`: `χ_t(x) = exp(∑_i ord(x_i) · (-t_i log q))`, where `χ_t` is the
  parameter character `parameterCharacter T t` and `q` is the residue cardinality.
- `affinePush T n : (F^×)^ι → (F^×)^κ`, `push(x)_k = ∏_i x_i^{n_{ik}}`, is a continuous
  homomorphism. By `affinePush_mem_commonNormKernel` it maps the norm-one subgroup into the
  norm-one subgroup. `ord_prod_zpow` computes the order of a product of integer powers.
- `affineCharacterMap T c n : ParameterCharacter T κ → ParameterCharacter T ι` is
  `χ ↦ χ_c · (χ ∘ push)`. By `affineCharacterMap_parameterPoint` it sends `χ_t` to `χ_{θ₀ t}`:
  both values are exponentials of the same linear form in `t`.

## Regular functions and polynomial numerators

- `characterPullback T Φ` is the algebra homomorphism `b ↦ b ∘ Φ`. Suppose each evaluation
  `χ ↦ Φ(χ)(x)` is a constant multiple of an evaluation `χ ↦ χ(y)`. Then
  `characterPullback_mem_regular` shows that pulling back along `Φ` preserves the Library's
  regular functions `Plancherel.unramifiedRegularFunctions`. The proof maps the generating
  set of the adjoined algebra (`AlgHom.map_adjoin`).
- `affineRegularPullback T c n b` is the pullback of `b` along `affineCharacterMap T c n`.
  `regularEval_affineRegularPullback` gives its value at `t` as `b(χ_{θ₀ t})`.
- `isPolynomialOperatorOn_matrixAffinePullback` pulls back polynomial operator families
  (`UnramifiedOperatorFamily.IsPolynomialOperatorOn`) along `affineCharacterMap T c n`: the
  coefficients of each finite expansion are pulled back and the vectors are kept.
- If `b(χ_s) ≠ 0` for some `s`, `dense_regularEval_ne_zero` shows that the set of `t` with
  `b(χ_t) ≠ 0` is dense. It uses `analyticOnNhd_regularEval` from `RegularEvalAnalytic`.
  Vanishing on a nonempty open set would force the entire function `t ↦ b(χ_t)` to vanish
  everywhere by the identity theorem
  (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).

## Restricted presentations

Let `P` be a presentation over `ℂ^ι` and suppose `P` is regular at `θ₀ s` for some `s`.

- `RationalFamily.affineRestrict` is a presentation over `ℂ^κ`. Its denominator is
  `affineRegularPullback T c n P.den`. Its chart numerator at `χ` is that of `P` at
  `affineCharacterMap T c n χ`, and its numerator at `t` is that of `P` at `θ₀ t`. The chart
  condition follows from `affineCharacterMap_parameterPoint`.
- `RationalFamily.denAt_affineRestrict`: the restricted denominator at `t` is
  `P.denAt (θ₀ t)`.
- `RationalFamily.isRestrictionOf_affineRestrict`: the restricted presentation is a
  restriction of `P` in the sense of `IsRestrictionOf`. The map `θ₀` is continuous; density
  comes from `dense_regularEval_ne_zero`; and the two numerators agree after clearing
  denominators, because the denominators and numerators coincide.
- `isHolomorphicAt_restricted_of_isRegularAt`: suppose a presentation with property
  `IsPresentation` is regular at `θ₀ s`. Then the restriction along `θ₀` of the family
  characterized by `IsPresentation` (`IsRestrictedPresentation IsPresentation θ₀`) is
  holomorphic at `s`.
- `isValueAt_restricted_of_isRegularAt`: under the same hypotheses, `P.value (θ₀ s)` is a
  value at `s` of the restricted family.

These results cover only points `s` where some presentation of the unrestricted family is
regular at `θ₀ s`. They say nothing about points where the restricted family is holomorphic
but every presentation of the unrestricted family is singular at `θ₀ s`.
