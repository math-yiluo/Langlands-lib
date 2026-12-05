# The orbit density in the chart of a twist of the base representative

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed pp. 312–313
(`waldspurger-2003-plancherel`), the density `µ` near a point of an orbit is
written as a function of the parameter `λ` of a twist `σ_λ` of one fixed
representative `σ`. This module expresses the density at every twist of the
base representative through one fraction computed on the base.

## Setting

The setting is that of `RationalSemistandardWavePacketWeakDualDensity` and
`RationalSemistandardWavePacketWeakRegularConull`. `t` is a component of the
semistandard spectral data and `n` a compact lift of a Weyl transporter to an
index `q`. `g` is the corresponding point of the compact subgroup and `χg` the
conjugated anchor cocharacter. For a representative `A` of the orbit of `t`,
`BgOf A` is the conjugated inducing representation. `Pbar` and `P'` are the
opposite and target parabolic presentations. `A₀` is the base representative
(`baseRepresentative`). For a unitary unramified character `x` of the
intrinsic Levi, `twistAt x` is the point of the orbit obtained by twisting the
base point by `x`. `Ψ x` is the image of `x` in the unitary characters of the
conjugated Levi, by restriction to the dynamic Levi
(`characterRestrictEquiv`) and then conjugation (`unitaryConjugateEquiv`).

## Statement

`componentDensity_twistAt`: let `p₁`, `p₂` be full-domain continuations of
the compact integrals from `Pbar` to `P'` and back on the smooth dual of
`BgOf A₀`. Assume they have nonempty open subsets of their domains and that
both round trips are one scalar on a nonempty open set of common regular
parameters. Let `S` be the fraction extracted from `p₂ ∘ p₁` by a normalized
coefficient `(v, ℓ)`, and let `S⁻¹` be regular at every unitary parameter.
Then for every unitary `x`,

```text
µ(twistAt x) = c_P · S⁻¹((Ψ x)⁻¹),
```

where `c_P` is the Plancherel constant `plancherelDensityConstant` of the
component and `S⁻¹(y)` is the value `rationalUnitaryValue`.

## Proof

Let `Az` be the literal twist of the base by `x`
(`unitaryOrbitParameterRepresentative`). Its orbit point is `twistAt x`. As in
`regularRepresentative_of_twist`, `targetTwistEquiv` and `twistEquivOfEqOne`
identify the twist of `BgOf A₀` by `τ`, the unitary parameter of `Ψ x`, with
`BgOf Az`. The dual identification `e'` identifies the twist of the smooth
dual of `BgOf A₀` by `τ⁻¹` with the smooth dual of `BgOf Az`
(`dualTwistEquiv`, `smoothContragredientEquiv`).

Transport `p₁`, `p₂` along `e'` (`compactContinuation_baseChange`) and the
coefficient `(v, ℓ)` along the compact base-change equivalence. By
`DynamicCommonLeviCompact.continuedCompositeRationalScalar_pair_baseChange`,
the round-trip fraction of the transported pair on the smooth dual of
`BgOf Az` is the translate of `S` by `τ⁻¹`.
`componentDensity_eq_dualRoundTrip` at the representative `Az` gives
`µ(twistAt x) = c_P · (translate of S)⁻¹(1)`. The value of a translate by the
unitary character `τ⁻¹` at `1` is the value at `τ⁻¹`
(`rationalUnitaryValue_translation`).

## Consequences

- `exists_forwardContinuation`: for every representative `A`, the compact
  integral from `Pbar` to `P'` on `BgOf A` has a full-domain continuation
  (`RationalOperatorContinuationData` on its full convergence domain), together
  with a nonempty open subset of that domain. The normalized opposite-to-target
  integral (`exists_normalizedOppositeToTarget`, module
  `RationalSemistandardWavePacketWeakRegularConull`) supplies an open
  convergence region, and the continuation is the one of
  `ActualOppositeFullDomainContinuationProof` for the square-integrable
  irreducible representation `BgOf A`.

- `sq_le_unitaryValue_of_density`: in the setting of
  `componentDensity_twistAt`, let `Q` be a regular function and `C` a constant
  with `|Q((Ψ x)⁻¹)|² ≤ C |µ(twistAt x)|` for every unitary `x`. Then at every
  unitary parameter `y`,

  ```text
  |Q(y)|² ≤ C |c_P| |S⁻¹(y)|.
  ```

  Apply the hypothesis at `x = Ψ⁻¹(y⁻¹)` and rewrite the density with
  `componentDensity_twistAt`.

- `exists_forwardTransposeClearing`: let `p₂` be a continuation of the
  integral from `P'` back to `Pbar` on the smooth dual of `BgOf A₀`, with a
  clearing presentation `c · num(p₂) = den(p₂) · N₂` for a polynomial family
  `N₂`. Then some full-domain continuation `p₀` of the forward integral on
  `BgOf A₀`, with a nonempty open subset of its domain, has a clearing
  presentation

  ```text
  c(z⁻¹) · num(p₀)(z) = den(p₀)(z) · N₀(z)
  ```

  for a polynomial family `N₀`; `c(z⁻¹)` is the regular function
  `unramifiedRegularInversion c`. The forward operator is the transpose of the
  reverse operator on the smooth dual for the invariant pairing given by the
  positive invariant form of the square-integrable representation
  (`squareIntegrableCentralSubgroupForm`). The pair Haar reciprocity
  (`DynamicCommonLeviPairDual.pairHaarReciprocity`) and the splitting of the
  special compact subgroup along both parabolics
  (`commonDecomposition_projection_mem_of_specialCompact`) are the hypotheses
  of `DynamicCommonLeviPairTransposeClearing.exists_transposeClearing`, which
  gives the statement.
