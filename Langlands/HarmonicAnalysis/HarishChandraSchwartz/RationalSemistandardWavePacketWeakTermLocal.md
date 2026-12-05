# The local cleared form of the regularized Weyl coefficient

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed pp. 312–313
(`waldspurger-2003-plancherel`), near a point of an orbit the intertwining
terms of all Weyl elements are multiplied by one product of root factors in
the parameter `λ` of a twist `σ_λ` of a fixed representative `σ`. After this
multiplication they extend continuously to the regularizing parameter `0`.
The factor is shifted with the regularizing parameter and controlled by a
ratio bound. This module proves these facts for one Weyl element in the
coordinates of the base representative.

## Setting

The setting is that of `RationalSemistandardWavePacketWeakChartDensity` and
`RationalSemistandardWavePacketWeakTermChart`. `n` is a compact lift of a Weyl
transporter from the component `t` to `q`, with point `g` and conjugated
anchor cocharacter `χg`. `Lg` is its parameter scheme and `Ψ x` the image of a
unitary character `x` of the intrinsic Levi in the unitary characters of the
conjugated Levi. `twistAt x` is the twist of the base point of the orbit by
`x`. For `ε ∈ ℝ`, `zε` is the regularized operator parameter: the conjugated
trivial parameter times the regularizing modulus power
`modulusParameter … ε`, with `zε = 1` at `ε = 0`. `µ` is the component density
`GlobalForm.componentDensity`.

## Statements

- `conjugateDynamicEquivU`: the identification of conjugated inducing objects
  for the opposite compact lift induced by an isomorphism of orbit
  representatives (`conjugateDynamicEquiv`).

- `exists_localClearedForm_of_clearing`: let `Q`, `U₁`, `U₂` be regular
  functions with `U₁`, `U₂` nonzero at every unitary parameter. Let
  `c₀ · num = den · N₀` and `c₁ · num = den · N₁` be clearing presentations of
  full-domain continuations of the forward integrals, for the opposite compact
  lift, on the conjugated base object and on its smooth dual, with
  `c₀(y) = U₂(y⁻¹) Q(y⁻¹)` and `c₁(y) = U₁(y) Q(y)`. Then for every chart
  point `x₀` there are an open `U ∋ x₀`, an `ε₁ > 0` and a function `G`
  continuous on `U × [0, ε₁)` such that

  ```text
  Q((Ψ x)⁻¹) · Q((Ψ x)⁻¹ zε⁻¹) · fiber(A, ε) = G(x, ε)
  ```

  for `x ∈ U`, `0 < ε < ε₁`, both values of `Q` nonzero, and every
  representative `A` with orbit point `twistAt x`.

- `exists_localClearedForm`: the same conclusion for every nonzero regular
  `Q` whose square is bounded by the density in the chart:
  `|Q((Ψ x)⁻¹)|² ≤ C |µ(twistAt x)|` for every unitary `x`.

- `exists_referencePole`: for the compact lift `n` there are a list of unitary
  basis poles with nonzero product `Q` (`rationalUnitaryPoleProduct`), a
  constant `C ≥ 0` and a continuous function `h` on the unitary characters
  with

  ```text
  |Q((Ψ x)⁻¹)|² ≤ C |µ(twistAt x)|,   µ(twistAt x) = h(x) Q((Ψ x)⁻¹)².
  ```

- `modulusParameter_pos`: the regularizing modulus parameter has positive
  real values.

- `exists_localFactor`: let `n₀` be a second compact lift (the reference),
  `Q₀` a nonzero product of unitary basis poles for `n₀` and `Ψ₀` its chart,
  with `|Q₀((Ψ₀ x)⁻¹)|² ≤ C |µ(twistAt x)|`. For every chart point `x₀` there
  are an open `U ∋ x₀`, an `ε₁ > 0`, a function `G` continuous on
  `U × [0, ε₁)` and a continuous function `f` with

  ```text
  f(x, 0) = Q₀((Ψ₀ x)⁻¹),   |Q₀((Ψ₀ x)⁻¹)| ≤ 2 |f(x, ε)| for 0 ≤ ε < ε₁,
  Q₀((Ψ₀ x)⁻¹) · f(x, ε) · fiber_n(A, ε) = G(x, ε)
  ```

  for `x ∈ U`, `0 < ε < ε₁` with `Q₀((Ψ₀ x)⁻¹) ≠ 0`, and every representative
  `A` with orbit point `twistAt x`.

- `exists_referenceChart`: for a reference compact lift `n₀` there are
  continuous functions `ℓ`, `h` on the unitary characters such that
  `ℓ(s ·)` is nonzero almost everywhere for the Haar measure
  `SourceMeasure.unitaryCharacterHaar` and every `s`,
  `µ(twistAt x) = h(x) ℓ(x)²`, and for every compact lift `n` and every chart
  point `x₀` the data of `exists_localFactor` exist with `f(x, 0) = ℓ(x)`, the
  identity being stated for `commonLeviRegularizedWeakIntertwiningTerm` at
  the orbit point `twistAt x`.

## Proofs

`exists_localClearedForm_of_clearing`. The target compact pictures of the
opposite comparison along the literal twists form a finite smooth family
(`WeylSections.finiteSmooth_targetCompact`), so the vector `W(z)` of
`regularizedWeakIntertwiningFiber_eq_cleared` is a finite sum `Σ fᵢ(z) wᵢ`
with continuous coefficients. The set of `(x, ε)` where `U₂((Ψ x)⁻¹ zε⁻¹)` and
`U₁((Ψ x)⁻¹)` are nonzero is open and contains `(x₀, 0)`, so it contains a
product `U × [0, ε₁)`. Take

```text
G(x, ε) = γ⁻¹ · τ_x(m) · (U₂((Ψ x)⁻¹ zε⁻¹) U₁((Ψ x)⁻¹))⁻¹
          · coefficient at m of (N₀(τ_x zε) ⊗ N₁(τ_x⁻¹)) W(z_x),
```

where `z_x` is the target coordinate of `x` and `τ_x` the conjugated unitary
parameter of the twist, equal to `Ψ x`. It is continuous on `U × [0, ε₁)` by
`continuous_tensorMap_polynomial_sum` and continuity of regular functions.
For the identity, a representative `A` with orbit point `twistAt x` is
isomorphic to the literal twist by `x`, because their classes agree. The
induced identification of the trivial twists of the conjugated inducing
objects is `trivialTwistEquiv⁻¹ ∘ conjugateDynamicEquivU ∘ trivialTwistEquiv`:
removal of the trivial twist, then the conjugated isomorphism
`conjugateDynamicEquivU`, then reinsertion of the trivial twist.
`regularizedWeakIntertwiningFiber_eq_cleared` then gives the fiber. With
`c₀(τ_x zε) = U₂ Q` at `(Ψ x)⁻¹ zε⁻¹` and `c₁(τ_x⁻¹) = U₁ Q` at `(Ψ x)⁻¹`,
multiplying by the two values of `Q` cancels them.

`exists_localClearedForm`. `exists_dualScalarContinuations` gives full-domain
continuations `p₁`, `p₂` of the forward and reverse integrals on the smooth
dual of the conjugated base object, with a common scalar region. The density
bound for `Q` gives the bound of `exists_dualPoleData_of_sqBound` through
`sq_le_unitaryValue_of_density`. That lemma gives pole presentations of `p₁`,
`p₂` cleared by `U₁ Q` and `U₂ Q`, which clear the continuations
(`DynamicCommonLeviPairTransposeClearing.clearing_of_polePresentation`).
`exists_forwardTransposeClearing` transposes the clearing of `p₂` into a
clearing of a forward continuation `p₀` on the conjugated base object by
`y ↦ U₂(y⁻¹) Q(y⁻¹)`. The data, stated for `n`, are then passed at the types
of the opposite compact lift, whose point is definitionally the same, and
`exists_localClearedForm_of_clearing` applies.

`exists_referencePole`. `exists_dualPoleData` gives the product `Q` of unitary
basis-coordinate roots, a presentation `n / d` of `S⁻¹` with `d` free of
unitary zeros and `Q² ∣ n`, and the bound `|Q|² |d| ≤ c |n|`.
`componentDensity_twistAt` gives `µ(twistAt x) = c_P · (n / d)((Ψ x)⁻¹)`.
The Plancherel constant `c_P` is positive (`plancherelDensityConstant_pos`).
So `C = c / c_P` and `h = c_P · (n / Q²) / d`, evaluated at `(Ψ x)⁻¹`, work.
The product `Q` is nonzero because each root factor is
(`RationalUnitaryBasisPole.factor_ne_zero`).

`exists_localFactor`. Transport `Q₀` to the parameters of `n` along
`ActualConjugateLeviV3.conjugateParameterIso` (module
`ActualConjugateLeviParameterTransport`): the transported function `Q_n`
satisfies `Q_n((Ψ x)⁻¹) = Q₀((Ψ₀ x)⁻¹)`, so it is nonzero and satisfies the
same density bound. `exists_localClearedForm` applies to `Q_n`. Take
`f(x, ε) = Q_n((Ψ x)⁻¹ zε⁻¹)`. It equals `Q₀((Ψ₀ x)⁻¹ p_ε)` for the
transported shift `p_ε` of `zε⁻¹`, which has positive real values
(`modulusParameter_pos`). The shift bound
`norm_rationalUnitaryPoleProduct_le_shift` gives
`|Q₀((Ψ₀ x)⁻¹)| ≤ c(p_ε) |f(x, ε)|`. The shift constant `c(p_ε)` is
continuous in `ε` and equals `1` at `ε = 0`
(`rationalUnitaryPoleShiftConstant_one`), so it is below `2` on some
`[0, ε₂)`. Shrinking `ε₁` to `min ε₁ ε₂` gives the bound. In particular
`f(x, ε) ≠ 0` wherever `Q₀((Ψ₀ x)⁻¹) ≠ 0`, so the identity of
`exists_localClearedForm` applies.

`exists_referenceChart`. Take `ℓ(x) = Q₀((Ψ₀ x)⁻¹)` and `h` from
`exists_referencePole` for `n₀`. A nonzero regular function is nonzero almost
everywhere for every Haar measure on the unitary characters
(`ae_rationalUnitaryRegularRestriction_ne_zero`, module
`RationalUnitaryRegularConull`), so `ae_ne_zero_inv_translate` (module
`RationalSemistandardWavePacketWeakPoleChart`) gives the statement for the
translates. The local data are those of `exists_localFactor`. The term
`commonLeviRegularizedWeakIntertwiningTerm` at `twistAt x` is the regularized
Weyl fiber of a chosen representative with orbit point `twistAt x`.
