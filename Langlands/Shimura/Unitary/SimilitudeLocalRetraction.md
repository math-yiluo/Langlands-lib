# Local square roots and the local retraction onto similitudes

This module works in a complete normed real algebra `𝔄` (for instance a
finite product of complex matrix algebras with an operator norm). It
contains two pieces of real differential calculus that are used to compare
smoothness on a group of similitudes with smoothness in the ambient algebra.

Fix a continuous real linear map `τ : 𝔄 → 𝔄` with `τ 1 = 1`,
`τ (a b) = τ b τ a` and `τ (τ a) = a` (an involution reversing products).
An element `x` of `𝔄` is a *similitude* with multiplier `c ∈ ℝ` when
`x τ(x) = c · 1`.

## Statements

- `squareDeriv s` is the continuous linear map `h ↦ s h + h s`;
  `hasFDerivAt_square` states that it is the Fréchet derivative of the
  squaring map `x ↦ x x` at `s`, and `isUnit_squareDeriv_one` that at
  `s = 1` it is invertible (it is multiplication by `2`). These three hold
  for every normed real algebra; completeness is not used.

- `exists_localSqrt` (local square roots): for a continuous map `τ` with
  `τ 1 = 1` and `τ (a b) = τ b τ a`, there are an open set `V` containing
  `1` and a map `q`, infinitely differentiable on `V`, with `q 1 = 1`, and
  for every `y ∈ V`: `q(y) q(y) = y`, `q(y)` is a unit, and `τ(q(y)) = q(y)`
  whenever `τ(y) = y`.

- `exists_similitudeRetraction` (local retraction onto similitudes): let
  `τ` be as above (continuous, real linear, involutive, reversing products),
  `ℓ : 𝔄 → ℝ` a continuous linear functional with `ℓ 1 = 1`, and `x₀` a
  unit with `x₀ τ(x₀) = c₀ · 1` for some real `c₀ ≠ 0`. Put
  `m(x) = ℓ(x τ(x))`. There are an open set `Ω` containing `x₀` and a map
  `r : 𝔄 → 𝔄` such that `r`, `x ↦ r(x)⁻¹` (the ring inverse) and
  `x ↦ m(x)⁻¹` are infinitely differentiable on `Ω`, and for every `x ∈ Ω`:
  `r(x)` is a unit, `m(x) ≠ 0`, `r(x) τ(r(x)) = m(x) · 1`, and `r(x) = x`
  whenever `x τ(x)` is a real multiple of `1`.

  So `r` maps `Ω` into the unit similitudes, with multiplier `m`, and fixes
  every similitude in `Ω`. Composing a function on the unit similitudes
  with `r` therefore gives a function on the open set `Ω` of the ambient
  algebra that agrees with it at every similitude in `Ω`.

## Proof

For `exists_localSqrt`: squaring is infinitely differentiable with
derivative `squareDeriv s` at `s`. The set `U` of `s` at which this
derivative is invertible is open, as the preimage of the open set of units
of the Banach algebra of continuous linear endomorphisms of `𝔄`
(`Units.isOpen`), and contains `1`. The inverse function theorem in the
form `ContDiffAt.toOpenPartialHomeomorph` gives an open partial
homeomorphism `P`, equal to squaring on its source, around `1`, and
`OpenPartialHomeomorph.contDiffAt_symm` shows that its inverse is
infinitely differentiable at each point of the target whose image lies in
`U`. Take `q = P.symm` and `V` the set of points of the target whose image
under `q` lies in `U`, in the units of `𝔄`, and in the preimage under `τ`
of the source of `P`. Then `q(1) = 1` because `P(1) = 1`. If `τ(y) = y`,
then `τ(q(y))` lies in the source of `P` and
`τ(q(y)) τ(q(y)) = τ(q(y) q(y)) = τ(y) = y = q(y) q(y)`, so injectivity of
`P` on its source gives `τ(q(y)) = q(y)`.

For `exists_similitudeRetraction`: put `N(x) = x τ(x)`, `m(x) = ℓ(N(x))`
and `h(x) = m(x)⁻¹ N(x)`, and define `r(x) = q(h(x))⁻¹ x` with `q` from
`exists_localSqrt`. Let `Ω` be the set of units `x` with `m(x) ≠ 0` and
`h(x) ∈ V`. It is open, as the preimage of `V` under the map `h`, which is
continuous on the open set where `x` is a unit and `m(x) ≠ 0`. It contains
`x₀`, since `m(x₀) = c₀ ℓ(1) = c₀ ≠ 0` and `h(x₀) = 1`. The maps `N`, `m`,
`h`, `q ∘ h` and `r` are infinitely differentiable on `Ω` by the chain rule
and the smoothness of inversion at units (`contDiffAt_ringInverse`), which
also gives the smoothness of `x ↦ r(x)⁻¹`.

Since `τ(N(x)) = N(x)`, also `τ(h(x)) = h(x)`, so `s = q(h(x))` satisfies
`τ(s) = s` and `τ(s⁻¹) = s⁻¹`. Then, with `N(x) = m(x) h(x) = m(x) s s`,

`r(x) τ(r(x)) = s⁻¹ x τ(x) τ(s⁻¹) = s⁻¹ (m(x) s s) s⁻¹ = m(x) · 1`.

If `N(x) = c · 1`, then `m(x) = c` and `h(x) = 1`, so `q(h(x)) = 1` and
`r(x) = x`.
