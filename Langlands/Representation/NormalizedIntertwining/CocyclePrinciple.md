# Continuation of composition identities among rational families

Notation follows the module `Langlands.Representation.NormalizedIntertwining.Basic`. A
`RationalFamily π π' θ θ'` is a family of intertwining maps `num t : I(π, θ t) → I(π', θ' t)`
with a nonzero regular denominator `den`, whose compact-picture form (`chartNumerator`) is a
polynomial in the unramified character `parameterPoint T t`. Its value at `t` is
`value t = (denAt t)⁻¹ • num t`, and it is regular at `t` when `denAt t ≠ 0`.

The module proves the analytic continuation principle used for the cocycle relation of the
normalized intertwining operators (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1).
A composition identity among rational families that holds on a nonempty open set of
parameters holds for all parameters. It also proves the formal consequences for chains of
three compositions. These results are the "rational continuation" step of the standard
argument: an identity proved where the intertwining integrals converge extends to all
parameters.

## Entire families from chart numerators

- `IsEntireFamily.comp_clm`: an entire vector family (module
  `Langlands.Representation.NormalizedIntertwining.CocycleAnalytic`) precomposed with a
  continuous linear map of parameters is entire.
- `RationalFamily.isEntireFamily_chartNumerator`: for a fixed compact-picture vector `v`,
  `t ↦ chartNumerator (parameterPoint T t) v` is an entire family. The polynomial form of
  the chart numerator writes it as `Σ_l (regularEval T (b l) t) • w l`, and each coefficient
  is entire by `analyticOnNhd_regularEval`.
- `RationalFamily.isEntireFamily_chartNumerator_comp`: the chart numerator of a second family,
  taken at a linear change of parameter `L t` and applied to an entire family `E t` of chart
  vectors, is entire. Expand `E t = Σ_l c_l(t) • w_l` and use linearity of the chart
  numerator.
- `permutedParameterCLM σ` is the permutation of parameters `s ↦ σs` as a continuous linear map.
  By `permutedParameterCLM_apply` it agrees with `permutedParameter σ` by definition.

## The continuation principle

`comp_eq_of_eqOn_open` takes three rational families:

- `P₁ : I(π, s) → I(π₂, L s)`,
- `Q : I(π₂, s') → I(π₃, θ₃ s')`,
- `P₃ : I(π, s) → I(π₃, θ₃ (L s))`.

Here `L` is a linear map of parameters (given with a continuous linear map `Lc` equal to it).
Suppose the cleared identity

`den₃(s) · Q.num(L s) ∘ P₁.num(s) = (den₁(s) · den_Q(L s)) · P₃.num(s)`

holds for all `s` in a nonempty open set `U`. Then it holds for every `s`.

Proof. Fix `f ∈ I(π, s)`, and let `φ` be its restriction to `K` (`compactRestriction`).
Consider the chart-vector family

`E t = den₃(t) · Q.chart(L t)(P₁.chart(t) φ) − den₁(t) den_Q(L t) · P₃.chart(t) φ`.

By the lemmas above and `analyticOnNhd_regularEval` it is an entire family. For any `t` and any
`g ∈ I(π, t)` with restriction `φ`, the `chart` property of the three families shows
that `E t` is the restriction to `K` of the difference of the two sides of the cleared
identity at `t`, applied to `g`. The section `extendParameter f t` has restriction `φ`
by `compactRestriction_extendParameter` in
`Langlands.Representation.NormalizedIntertwining.CompactExtension`. Thus `E` vanishes on `U`.
By `IsEntireFamily.eq_zero_of_eqOn_open` it vanishes everywhere. At `t = s` with `g = f`
this says the two sides agree on `f` after restriction to `K`. If a section vanishes on
`K`, Iwasawa factorization writes every argument as `q k`, and parabolic covariance gives
zero there as well. This proves injectivity of restriction, so the two sides agree on `f`.

`cocycle_of_eqOn_open` is the special case of the cocycle shape: `P₁` presents
`I(π, s) → I(σπ, σs)`, `Q` presents `I(σπ, s') → I(σ'σπ, σ's')` and `P₃` presents
`I(π, s) → I(σ'σπ, σ'σs)`, with `L = permutedParameter σ`. It is obtained from
`comp_eq_of_eqOn_open` by instantiation. The identification of the shape
`permutedShape (permutedShape B σ) σ'` with `permutedShape B (σ' * σ)` is definitional,
and checking it is expensive, which is why the declaration raises `maxHeartbeats`.

## Values at regular points and chains

- `value_comp_of_cleared` and `cleared_of_value_comp`: at a point where `P₁`, `Q` (at
  `L s`) and `P₃` are all regular, the cleared identity above is equivalent to the identity
  of values `Q.value(L s) ∘ P₁.value(s) = P₃.value(s)`. The proofs are scalar algebra in the
  space of intertwining maps.
- `isOpen_dense_regular`: for a surjective linear map `L` of parameters, the set of `s` at
  which a family is regular at `L s` is open and dense. Its denominator composed with `L` is
  entire and not identically zero, because the denominator is nonzero somewhere and `L` is
  surjective. Then apply `IsEntire.isOpen_ne_zero` and `IsEntire.dense_ne_zero`.
- `isOpen_dense_inter`: the intersection of two open dense sets is open and dense.
- `isOpen_dense_chainRegular`: consider a chain `π₁ → π₂ → π₃ → π₄` along surjective linear
  parameter maps `L₁`, `L₂` (and any `L₃`) with six families: `A` over `L₁`, `B` over `L₂`,
  `C` over `L₃`, and `D`, `E`, `G` over the composites `L₂ ∘ L₁`, `L₃ ∘ L₂`, `L₃ ∘ L₂ ∘ L₁`.
  All six families, each at its own parameter, are regular simultaneously on an open dense
  set of `s`.
- `chain_comp_of_right`: suppose the cleared identities `D ~ B ∘ A`, `E ~ C ∘ B` and
  `G ~ E ∘ A` hold for all parameters. Then the cleared identity `G ~ C ∘ D` holds for all
  parameters.
- `chain_comp_of_left`: suppose `D ~ B ∘ A`, `E ~ C ∘ B` and `G ~ C ∘ D` hold for all
  parameters. Then `G ~ E ∘ A` holds for all parameters.

Proof of the two chain lemmas. On the open dense set of `isOpen_dense_chainRegular` the three
hypotheses become identities of values (`value_comp_of_cleared`). Composition of
intertwining maps is associative, so `C ∘ D = C ∘ B ∘ A = E ∘ A` as values there. Convert back
with `cleared_of_value_comp`. The resulting cleared identity holds on a nonempty open set,
so `comp_eq_of_eqOn_open` extends it to all parameters.
