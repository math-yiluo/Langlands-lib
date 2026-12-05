# Root factors on an orbit from factors on a covering chart

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed pp. 312–313
(`waldspurger-2003-plancherel`), the root factors near a point of an orbit are
written as functions of the parameter `λ` of a twist `σ_λ` of a fixed
representative. The orbit is the quotient of the unitary unramified
characters by a finite stabilizer, so a factor in `λ` gives a function on the
orbit through a local inverse of the twisting map. This module carries out
that passage in a purely topological and measure-theoretic setting.

## Statements

- `continuousInvEquiv X`: inversion of a commutative topological group `X` as
  a continuous group isomorphism.

- `ae_ne_zero_inv_translate`: let `b` be a function on a commutative
  topological group `Y` that is nonzero almost everywhere for every Haar
  measure on `Y`, and `Ψ : X → Y` a continuous group isomorphism. For every
  Haar measure `μ` on `X` and every `s ∈ X`, almost every `x` satisfies
  `b((Ψ(s x))⁻¹) ≠ 0`. The image of `μ` under `x ↦ Ψ(x)⁻¹` is a Haar measure
  (`ContinuousMulEquiv.isHaarMeasure_map`), and `μ` is invariant under left
  translation by `s` (`map_mul_left_eq_self`).

- `exists_poleData_of_chart`: let `X` be a commutative topological group, `O`
  a topological space and `twist : X → O` a surjective local homeomorphism
  whose fibres are translates by a finite set `S`:
  `twist x = twist y` implies `x = s y` for some `s ∈ S`. Let `μX`, `μO` be
  measures such that, for every open `E ⊆ X` with `μX`-null complement
  (`∀ᵐ z ∂μX, z ∈ E`) and
  every property `P` that holds at `twist z` for all `z ∈ E`, `P` holds
  `μO`-almost everywhere. Let `ℓ`, `h` be continuous functions on `X` such that
  `ℓ(s ·)` is nonzero `μX`-almost everywhere for every `s`, and
  `dens(twist x) = h(x) ℓ(x)²`. Let `W` be finite and `term : W → O → ℝ → ℂ`.
  Suppose that for every `w ∈ W` and every `x₀ ∈ X` there are an open
  `U ∋ x₀`, an `ε₁ > 0`, a continuous `f` and a `G` continuous on
  `U × [0, ε₁)` with

  ```text
  f(x, 0) = ℓ(x),   |ℓ(x)| ≤ 2 |f(x, ε)| for 0 ≤ ε < ε₁,
  ℓ(x) f(x, ε) term_w(twist x, ε) = G(x, ε)   for x ∈ U, 0 < ε < ε₁, ℓ(x) ≠ 0.
  ```

  Then for every `ω₀ ∈ O` there are a neighbourhood `N₀` of `ω₀`, an `ε₀ > 0`
  and data `r`, `e`, `B`, `ℓⱼ`, `f_wⱼ`, `h`, `g_w` with: each `f_wⱼ` and `g_w`
  continuous on `N₀ × [0, ε₀)`, `f_wⱼ(ω, 0) = ℓⱼ(ω)` and
  `|ℓⱼ(ω)| ≤ B |f_wⱼ(ω, ε)|` on `N₀` for `0 < ε < ε₀`, `h` continuous on `N₀`,
  and for `μO`-almost every `ω ∈ N₀`: all `ℓⱼ(ω) ≠ 0`,
  `dens(ω) = h(ω) ∏ ℓⱼ(ω)^{2 eⱼ}`, and
  `g_w(ω, ε) = ∏ (ℓⱼ(ω) f_wⱼ(ω, ε))^{eⱼ} · term_w(ω, ε)` for `0 < ε < ε₀`.
  The conclusion has exactly the shape of the conclusion of
  `CommonLeviRegularizedWeakPoleDataStatement`.

## Proof

Choose `x₀` with `twist x₀ = ω₀` and a local homeomorphism `e` of `twist` at
`x₀`, with inverse `κ` on its open target. For each `w` take the data of the
hypothesis at `x₀`, and let `ε₀` be the least of the `ε₁` (or `1` if `W` is
empty). Take `N₀ = target(e) ∩ κ⁻¹(⋂_w U_w)`, which is open and contains
`ω₀`, and the data

```text
r = 1, e = 1, B = 2, ℓ(ω) = ℓ(κ ω), f_w(ω, ε) = f_w(κ ω, ε), h(ω) = h(κ ω),
g_w(ω, ε) = G_w(κ ω, ε).
```

Continuity follows from continuity of `κ` on the target of `e`. For the
almost-everywhere statement take

```text
E = ⋂_{s ∈ S} {z : ℓ(s z) ≠ 0},
```

open as a finite intersection of open sets and conull as a finite intersection
of conull sets (`Filter.eventually_all_finite`). If `z ∈ E` and
`twist z ∈ N₀`, then `twist (κ (twist z)) = twist z`, so `κ (twist z) = s z`
for some `s ∈ S` and `ℓ(κ (twist z)) ≠ 0`. The density identity and the
identity for `g_w` are then the hypotheses at the point `κ (twist z)` of
`U_w`, whose image under `twist` is `twist z`.
