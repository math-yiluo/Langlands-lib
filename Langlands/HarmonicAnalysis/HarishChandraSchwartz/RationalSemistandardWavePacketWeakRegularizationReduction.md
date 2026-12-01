# Integrability of the regularized weak integrand from a Levi domination

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularizationReduction`.

The main theorem `commonLeviRegularizedWeakIntegrability_of_domination` proves
`CommonLeviRegularizedWeakIntegrabilityStatement` (module
`RationalSemistandardWavePacketWeakRegularization`) from two propositions:

- `OppositeWeakConstantTermIntegrabilityStatement` (module
  `RationalSemistandardWavePacketWeakIntegralInputs`): for every section `Y` and every
  `x ∈ M'`, the function `ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)` is integrable on the orbit `O`;
- `CommonLeviWeakTermDominationStatement` (module
  `RationalSemistandardWavePacketWeakDomination`): a nonnegative weight `Φ` on `M'` bounds the
  weak terms, and `u ↦ δ_{P̄'}(m_{P̄'}(u))^{1/2+ε} Φ(m m_{P̄'}(u))` is integrable on `U'` for
  every `ε > 0`.

The module does not prove these two propositions. The rest of the argument for the absolute
convergence of the double integrals (7) in Waldspurger's proof of VI.4.1(ii) (printed p. 310) is
proved here. Notation is as in `RationalSemistandardWavePacketWeakDomination`: `χ` presents `q`,
`M' = levi q`, `U' = radical q`, `P̄' = P(χ⁻¹)` with radical `Ū'`, `K` is the compact open
subgroup, `hFactor` an Iwasawa factorization along `P̄'` and `K`, and
`D = δ_{Ū'}^{1/2}` is `Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter χ)`.

## Generic lemmas

Namespace `Langlands.HarishChandraSchwartz`.

- `aestronglyMeasurable_prod_of_mul_right_invariant`: let `U` be a separable topological group
  with an open subgroup `H`, and `f` a complex function on `U × O`. If `f(x h, y) = f(x, y)` for
  `h ∈ H`, and every slice `y ↦ f(x, y)` is almost everywhere strongly measurable, then `f` is
  almost everywhere strongly measurable for every product measure `μU.prod νO`. The quotient
  `U ⧸ H` is discrete and separable, hence countable. The proof picks a representative of every
  coset and a measurable version of the slice at it. Measurability of functions on a countable
  product (`measurable_from_prod_countable_right`) makes the resulting function on `U × O`
  measurable. It agrees with `f` off a null set, because the countably many slice exceptions
  form a null set of `O` (`ae_all_iff`) and the projection to `O` is quasi measure preserving.
- `finite_image_of_isSmoothVector`: for a smooth vector `v` of a representation `σ` of a
  topological group and a compact set `K`, the translates `σ(k) v` with `k ∈ K` are finitely
  many. An open subgroup `H` fixes `v`, the image of `K` in the discrete space `G ⧸ H` is
  compact and so finite, and `σ(k) v` depends only on the coset `k H`.
- `exists_uniform_bound_of_finite`: if each member `Y` of a family of real functions is bounded
  by `c_Y Φ` with `Φ ≥ 0`, then on a finite set of indices one constant serves for all of them,
  namely the sum of the `|c_Y|`.

## Iwasawa coordinates along the opposite parabolic

Namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

- `oppositeIwasawaCoordinates r K hFactor g`: the pair `(m_{P̄'}(g), ū)` given by
  `sourceIwasawaCoordinates` for the semidirect decomposition `dynamic_isSemidirectDecomposition`
  of `P(χ⁻¹)`. Its first component is in the Levi `Z(χ⁻¹)(F)` and its second in the radical
  `Ū'`. These are the coordinates that `oppositeIwasawaLevi` and `oppositeIwasawaModulus` use.
- `oppositeIwasawaCompact r K hFactor g = (m_{P̄'}(g) ū)⁻¹ g`, with
  `oppositeIwasawaCompact_mem` (it lies in `K`, by `sourceIwasawaCoordinates_spec`) and
  `oppositeIwasawa_eq` (`g = m_{P̄'}(g) ū k`).
- `dynamicHalfModulus_oppositeIwasawa`: `D(m_{P̄'}(g))` is the square root of
  `oppositeIwasawaModulus r K hFactor g`; both sides unfold to the same modulus.

## The weak term of a right translate

- `dynamicConstantTerm_componentCoefficient_mul_radical`: for `n` in the radical `U(χ)(F)` of a
  dynamic parabolic, the constant term along `P(χ)` of `x ↦ E^G_P Y_ω(x n)` equals that of
  `E^G_P Y_ω`. The proof writes the orbit coefficient as a coefficient of the admissible
  normalized induced representation of a representative of `ω`, as
  `hasDynamicConstantTerm_componentCoefficient` does, and applies
  `Jacquet.dynamicConstantTerm_mul_radical`. In the construction of the constant term of a
  coefficient (Waldspurger, proof of Proposition I.6.2, printed p. 250) the vector enters only
  through its image in the Jacquet module, which `n` does not change.
- `componentCoefficient_mul_right`: the orbit coefficient of `ρ(g) Y`, the translate by
  `(g, 1)`, is `x ↦ E^G_P Y_ω(x g)` (from `componentCoefficient_act`).
- `oppositeWeakConstantTerm_mul_eq_of_eq`: if `g = m₁ n k` with `m₁ ∈ Z(χ⁻¹)(F)` and `n ∈ Ū'`,
  then the weak constant term along `P̄'` at `m` of `x ↦ E^G_P v_ω(x g)` is
  `D(m₁) (E^G_P (ρ(k) v)_ω)^w_{P̄'}(m m₁)`. The function `x ↦ E^G_P v_ω(x g)` is
  `x ↦ φ(x m₁)` with `φ(y) = E^G_P (ρ(k) v)_ω(y n)`. The lemma
  `weakPart_dynamicConstantTerm_translate` moves the translation by `m₁` out of the weak part,
  at the cost of the factor `D(m₁)`. Then `dynamicConstantTerm_componentCoefficient_mul_radical`
  removes `n`.
- `oppositeWeakConstantTerm_mul_eq_iwasawa`: the previous lemma at the chosen factorization
  `g = m_{P̄'}(g) ū k`, with `m m_{P̄'}(g) = m * oppositeIwasawaLevi r K hFactor g`. This is the
  identity Waldspurger uses on printed p. 310, where the translate of `ψ` by
  `(k_{P̄'}(u'), 1)` appears.

## Bounds and measurability

- `finite_translates`: the sections `ρ(k) v` with `k` in a compact set are finitely many. This is
  `finite_image_of_isSmoothVector` for the first-factor action, whose vectors are smooth by
  `componentFirstAction_isSmooth`.
- `exists_translate_bound`: if every weak term `μ(ω) (E^G_P Y_ω)^w_{P̄'}` is bounded by a multiple
  of `Φ ≥ 0`, then one constant bounds those of all the translates `ρ(k) v`, `k ∈ K`. It applies
  `exists_uniform_bound_of_finite` to the finite set of `finite_translates`.
- `aestronglyMeasurable_weakTerm`: suppose `ω ↦ μ(ω) (E^G_P Y_ω)^w_{P̄'}(m)` is integrable on `O`
  for every section `Y`. Then `(u, ω) ↦ μ(ω) (ρ(u) E^G_P v_ω)^w_{P̄'}(m)` is almost everywhere
  strongly measurable on `U' × O` for every measure on `U'`. An open subgroup `H` of `G` fixes
  `v` (`componentFirstAction_isSmooth`), so the function is right invariant in `u` under the
  open subgroup `H ∩ U'`. Its slice at `u` is the function of the section `ρ(u) v`, which is
  integrable and so almost everywhere strongly measurable. The radical `U'` is second countable,
  hence separable, and `aestronglyMeasurable_prod_of_mul_right_invariant` applies.

## The main theorem

`commonLeviRegularizedWeakIntegrability_of_domination C hindex Q hK hPK ρ hi hweak hdom` takes
`hweak : OppositeWeakConstantTermIntegrabilityStatement C hindex Q hK hPK ρ hi` and
`hdom : CommonLeviWeakTermDominationStatement C hindex Q hK hPK ρ hi` and proves
`CommonLeviRegularizedWeakIntegrabilityStatement C hindex Q hK hPK ρ hi`. Fix the hypotheses,
`τ`, `t`, `q`, `hFactor`, `v`, `m` and `ε > 0`, and write `δ(u)` for
`oppositeIwasawaModulus r K hFactor u`.

1. `hdom` gives `Φ ≥ 0`, the bounds for every section, and the integrability of
   `u ↦ δ(u)^{1/2+ε} Φ(m m_{P̄'}(u))` on `U'`. Then `exists_translate_bound` gives one constant
   `c` with `|μ(ω) (E^G_P (ρ(k) v)_ω)^w_{P̄'}(x)| ≤ c Φ(x)` for all `k ∈ K`, all `ω` and all
   `x ∈ M'`.
2. Measurability. The weak-term factor is almost everywhere strongly measurable on `U' × O` by
   `aestronglyMeasurable_weakTerm`, applied to `hweak` at the point `m`. The factor `δ(u)^ε` is
   continuous in `u`: `δ` is locally constant
   (`RationalDynamicSource.isLocallyConstant_iwasawaModulus`, which uses the compactness of `K`)
   and positive.
3. The bound. By `oppositeWeakConstantTerm_mul_eq_iwasawa` and
   `dynamicHalfModulus_oppositeIwasawa`, the norm of the regularized integrand at `(u, ω)` is
   `δ(u)^ε δ(u)^{1/2} |μ(ω) (E^G_P (ρ(k) v)_ω)^w_{P̄'}(m m_{P̄'}(u))|` with
   `k = oppositeIwasawaCompact r K hFactor u ∈ K`. By step 1 this is at most
   `c δ(u)^{1/2+ε} Φ(m m_{P̄'}(u))`.
4. The bound is the product of an integrable function of `u` and the constant function `1` on
   `O`. The orbit measure is finite, so the product is integrable on `U' × O`
   (`Integrable.mul_prod`). `Integrable.mono'` concludes.

### Relation to the source

Waldspurger's argument on printed p. 310 bounds each summand of the expansion (6) of the weak
constant term at `m m_{P̄'}(u')` by `c Ξ^{M}(m m_{P̄'}(u'))`, uniformly in `u'`, `ω` and the
Weyl element. Then the inner integrals in (7) converge by Lemmas II.3.4 and II.4.3. Here
the bound and the integral are the two clauses of `CommonLeviWeakTermDominationStatement`, for
the weight `Φ` that statement provides. The reduction to the translates `ρ(k) v` with `k` in the
compact group `K` is the step that makes the bound uniform in `u'`. Waldspurger leaves the joint
measurability of the integrand on `U' × O` implicit. Here it comes from the integrability over
`O` in `OppositeWeakConstantTermIntegrabilityStatement` and the smoothness of `v`.
