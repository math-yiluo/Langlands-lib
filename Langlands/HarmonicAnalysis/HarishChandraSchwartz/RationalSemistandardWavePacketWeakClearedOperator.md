# Values of the compact operators from a pole-clearing presentation

The density-free Weyl coefficient `commonLeviRegularizedWeakIntertwiningTerm`
(module `RationalSemistandardWavePacketWeakIntertwiningTerm`) uses the
selected compact operator `compactOperatorAt`. At a parameter of the full
convergence domain this is the compact integral. Otherwise it is the value of
some continuation from an open convergence region (`ContinuedPair`) that is
regular there, and `0` if there is none. In Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, VI.4.1(ii),
printed p. 312 (`waldspurger-2003-plancherel`), the operators are multiplied
by products of root factors that make them holomorphic. This module computes
the selected operator from such a clearing presentation.

The setting is that of `RationalSemistandardWavePacketWeakRegularOperator`.
`χ` has literal Levi `M(F)`, the cocharacters `ψ`, `ψ'` have the centralizer
of `χ`, and `K` is in Iwasawa position for `P(ψ)` and `P(ψ')`. `J` is the
compact integral from `P(ψ)` to `P(ψ')` on a representation `A` of `M(F)`, with
full convergence domain `Ω`, and `p` is a continuation of `J` on `Ω`
(`RationalOperatorContinuationData`).

## Uniqueness of continued values

- `pair_continuedOperator_eq_fullDomain`: a continuation `q` from an open
  convergence region has the same value as `p` wherever both are regular. Both
  agree with `J` on the region of `q`, so this is
  `rationalOperatorContinuationData_natural` with identity maps.
- `pair_continuedOperator_eq_pair`: two continuations `q₁`, `q₂` from open
  convergence regions have the same value wherever both are regular. The
  regular region of `q₂` is dense, since its denominator is a nonzero regular
  function (`rationalUnramifiedRegular_dense_nonzero`). So it meets the region
  of `q₁` in a nonempty open set. There `q₁` equals `J`, `J` equals `p`, and
  `p` equals `q₂` by the previous item. Two rational families that agree on a
  nonempty open set agree on their common regular region
  (`rationalUnramifiedOperator_eq_of_eqOn_isOpen`).
- `compactOperatorAt_eq_pairValue`: the selected operator at `z` is the value
  at `z` of any continuation from an open convergence region that is regular
  at `z`. On `Ω` this is `compactOperatorAt_eq_pair`. Off `Ω` the selection is
  some regular continuation, and the previous item applies.

## Clearing presentations

Let `D` be a nonempty open subset of `Ω`, `c` a nonzero regular function and
`N` a polynomial operator family with

```text
c · (numerator of p) = (denominator of p) · N.
```

- `clearingPair` is the continuation with region `D ∩ {c ≠ 0}`, denominator
  `c` and numerator `N`. The region is nonempty because `{c ≠ 0}` is dense. On
  `Ω` the denominator of `p` is nonzero and clears `J`, so `N = c · J` there.
- `compactOperatorAt_eq_of_clearing`: wherever `c(z) ≠ 0`, the selected
  operator at `z` is `c(z)⁻¹ · N(z)`. Indeed `z` is regular for
  `clearingPair`.

## Twist of the inducing representation

`compactOperatorAt_baseChange_eq_of_clearing`: let `e` identify the twist of
`A` by the unramified character `τ` with a representation `B`. Let `E₀`, `E₁`
be the induced equivalences of the compact pictures of `P(ψ)` and `P(ψ')`
(`DynamicCommonLeviCompact.compactBaseChange`). If `c · num = den · N` for a
full-domain continuation `p` on `A`, then wherever `c(τ y) ≠ 0`, the selected
operator on `B` at `y` is

```text
c(τ y)⁻¹ · E₁ ∘ N(τ y) ∘ E₀⁻¹.
```

The proof applies `compactOperatorAt_eq_of_clearing` on `B` to the
transported continuation `compactContinuation_baseChange`. Its denominator is
the translate of that of `p` and its numerator is `E₁ ∘ num(τ ·) ∘ E₀⁻¹`. The
transported clearing data are the translate of `c` and `E₁ ∘ N(τ ·) ∘ E₀⁻¹`,
with the open set `τ⁻¹ D` of the domain of `B`
(`pairFullDomainRegion_baseChange_iff`).

## The opposite coefficient under a twist

`compactOppositeCoefficientAt` (module `RationalSemistandardWavePacketWeakRegularOperator`)
evaluates both factors of a compact tensor for the parabolic `P'` at the
identity of `K` and takes the resulting matrix coefficient at a point `m` of
`M(F)`. `compactOppositeCoefficientAt_baseChange`: let `a` identify the twist
of `A` by `τ` with `B`. Apply the compact base change along `a` to the first
factor and along its smooth-dual companion
(`ActualCommonLeviCompactTensor.dualBaseChangeEquiv`) to the second. The
coefficient of the result at `m` is the value at `m` of the twisting
character, times the coefficient of the original tensor. On a pure tensor
with values `u` and `λ` at the identity, the new coefficient is
`λ(a⁻¹ B(m) a u)`. Because `a` intertwines the twisted action with `B`, this
equals `λ(τ(m) A(m) u)`.

`compactOppositeCoefficientAt_chartBaseChange` restates this with
`ActualCommonLeviCompactTensor.chartBaseChange`, the tensor product of the two
compact base changes.

## Both operators through a chart base change

`tensorMap_compactOperatorAt_chartBaseChange`: let `e` identify the twist of
`A` by `τ` with `B`. Let `c₀ · num = den · N₀` be a clearing presentation of a
full-domain continuation `p₀` of the compact integral on `A`, and
`c₁ · num = den · N₁` one of a full-domain continuation `p₁` on the smooth
dual of `A`; both are stated with `UnramifiedOperatorFamily.IsClearing`.
Wherever `c₀(τ y) ≠ 0` and `c₁(τ⁻¹ y') ≠ 0`,

```text
(J_B(y) ⊗ J_B̌(y')) ∘ chartBaseChange_P(ψ) e
  = (c₀(τ y) c₁(τ⁻¹ y'))⁻¹ · chartBaseChange_P(ψ') e ∘ (N₀(τ y) ⊗ N₁(τ⁻¹ y')),
```

where `J` denotes the selected operator `compactOperatorAt`. The proof applies
`compactOperatorAt_baseChange_eq_of_clearing` on `A` along `e` and on the
smooth dual along `dualBaseChangeEquiv χ τ e`, and compares both sides on pure
tensors (`TensorProduct.ext'`, `chartBaseChange_tmul`,
`TensorProduct.smul_tmul_smul`).

## The opposite coefficient from clearing presentations

The setting adds a cocharacter `χ`, two parabolic presentations `P`, `P'` for
`χ` and `K`, and the squared-modulus compatibility `hδ` of the pair.
`oppositeCoefficient` (module `RationalSemistandardWavePacketWeakIntertwiningTerm`)
applies the selected operators from `P` to `P'` at the parameter `y` on `B`
and at `z⁻¹` on the smooth dual of `B` to a coefficient vector `w` at the
input parameter `z`, and takes the opposite coefficient at `m`.

- `oppositeCoefficient_eq_of_chartBaseChange`: let `a` identify the twist of
  `A` by `τ` with `B`, and let the compact chart of `w`
  (`compactTensorEquiv`) be `chartBaseChange` along `a` of a vector `x` of the
  compact fiber of `A`. With clearing presentations as above for the
  full-domain continuations from `P` to `P'` on `A` and on its smooth dual,
  wherever `c₀(τ y) ≠ 0` and `c₁(τ⁻¹ z⁻¹) ≠ 0`,

  ```text
  oppositeCoefficient_B(z, y, w, m)
    = τ(m) · (c₀(τ y)⁻¹ c₁(τ⁻¹ z⁻¹)⁻¹) · coefficient_A at m of (N₀(τ y) ⊗ N₁(τ⁻¹ z⁻¹)) x.
  ```

  Proof: `oppositeCoefficient_eq_compactValue` (module
  `RationalSemistandardWavePacketWeakRegularOperator`) reads the opposite
  coefficient through the compact chart of `w`. Replace that chart by
  `chartBaseChange a x`, apply `tensorMap_compactOperatorAt_chartBaseChange`
  with `y' = z⁻¹`, and then `compactOppositeCoefficientAt_chartBaseChange`.

- `oppositeCoefficient_eq_of_unitaryChart`: the same formula at a unitary
  input parameter `z`, with the compact chart of `w` read through
  `ActualConjugateLeviCoherence.unitaryChart`, which is the compact chart at
  the underlying unramified parameter.
