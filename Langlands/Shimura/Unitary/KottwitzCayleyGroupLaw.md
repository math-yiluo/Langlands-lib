# The group law of the Cayley chart on a commutative centralizer

`KottwitzOrbitalCentralizer` normalizes centralizer Haar measures by Cayley
boxes. A tangent vector `z = (z₁, z₂)` in `(S ⊗[ℚ] A) × S` has the Cayley point
`g` when

- `1 - t` is a unit,
- `g₁ (1 - t) = s (1 + t)`, and
- `g₂ = s²`,

where `t = (z₁ - z₂/2)/2` and `s = 1 + z₂/2` (`IsCayleyPoint`). This module
computes how Cayley points multiply when the centralizer subalgebra of the
reference point `x` is commutative. The module `KottwitzCayleyChart` turns
these identities into norm estimates.

## Identities in a commutative ring

For elements of a commutative ring `C`:

- `cayley_mul_rel`: if `g (1 - t) = s (1 + t)`, `g' (1 - t') = s' (1 + t')`
  and `u (1 + t t') = 1`, then `g g'` satisfies the Cayley relation with
  coordinate `(t + t') u` and multiplier root `s s'`.
- `one_sub_cayley_add`: under `u (1 + t t') = 1`,
  `1 - (t + t') u = (1 - t)(1 - t') u`.
- `cayley_rel_unique`: two Cayley relations for the same `g` and `s`, with
  `2 s` a unit, have the same coordinate.
- `cayley_inv_rel`: if `g (1 - t) = s (1 + t)` and `g`, `s` have inverses
  `gi`, `si`, then `gi (1 + t) = si (1 - t)`.

Each is a `linear_combination` of the hypotheses.

## Cayley coordinates

Over a field `S` of characteristic zero:

- `cayleyT z = (z₁ - z₂/2)/2` and `cayleyS z = 1 + z₂/2`.
- `ofCayley t s = (2 t + (s - 1), 2 (s - 1))` is the inverse:
  `cayleyT_ofCayley`, `cayleyS_ofCayley`, `ofCayley_cayley`,
  `ofCayley_injective`.
- `isCayleyPoint_iff` restates `IsCayleyPoint` in these coordinates. It holds
  by definition.

## Cayley points

Let `ρ` be the involution of `S ⊗[ℚ] A`.

- `points_ext`: points with equal unit and multiplier parts are equal.
- `involution_sub`, `involution_neg` and `isUnit_involution` are the
  additive and unit properties of `ρ`.
- `IsCayleyPoint.isUnit`, `.rel` and `.mult` are the three conditions.
  `IsCayleyPoint.cayleyS_ne_zero`: `s ≠ 0`, since `s² = g₂` is a unit.
- `IsCayleyPoint.unique`: a tangent vector has at most one Cayley point.
  Cancel the unit `1 - t` in the relation.
- `IsCayleyPoint.inv`: if `ρ(t) = -t`, then `g⁻¹` is the Cayley point of
  `ofCayley (-t) s⁻¹`. Here `1 + t = ρ(1 - t)` is a unit.
- `commute_of_mem_twistedCentralizer_id` and
  `mem_twistedCentralizer_id_of_commute`: a point lies in the ordinary
  centralizer of `x` exactly when its unit part commutes with that of `x`.
  The multiplier parts always commute.
- `mem_centralizer_of_mem_twistedCentralizer_id`: the unit part of an element
  of the centralizer lies in `Subalgebra.centralizer S {x₁}`.

## Tangent vectors and the group law

- `isCentralizerTangent_id_ofCayley_iff`: `ofCayley t s` is tangent to the
  ordinary centralizer of `x` exactly when `ρ(t) = -t` and `t` commutes with
  `x₁`. Divide the tangent equations by `2`.
- `IsCentralizerTangent.cayley`: the same, for the coordinates of a tangent
  vector.
- `exists_isCayleyPoint`: a tangent vector with `1 - t` a unit and `s ≠ 0`
  has a Cayley point in the centralizer of `x`. With `a = 1 - t` and
  `b = ρ(a) = 1 + t`, the point is `(s b a⁻¹, s²)`. It is a similitude because
  `a` and `b` commute, and it commutes with `x` because `t` does.
- `IsCayleyPoint.mul`: let the centralizer subalgebra of `x₁` be commutative.
  If `g` and `g'` in the centralizer are the Cayley points of tangent vectors
  `z` and `z'`, and `u` is a two-sided inverse of `1 + t t'`, then
  `ofCayley ((t + t') u) (s s')` is tangent and has the Cayley point `g g'`.
  The proof equips the centralizer subalgebra with a commutative ring
  structure and applies `cayley_mul_rel` and `one_sub_cayley_add` there.
  Tangency uses `ρ(u) = u`, which holds because `ρ` fixes `1 + t t'` when
  `t` and `t'` commute.
- `IsCayleyPoint.eq_of_eq`: two tangent vectors with the same Cayley point
  and with `s + s' ≠ 0` are equal. `s² = s'²` gives `s = s'`. Then
  `v = g₁ + s` satisfies `v (1 - t) = 2 s`, so `v` is a unit, and the two
  relations give `v (t' - t) = 0`.

## Source

The Cayley transform `X ↦ (1 + X/2)(1 - X/2)⁻¹` is the classical chart of a
group near the identity whose derivative at `0` is the identity. In the
normalization of `IsCayleyPoint`, the multiplier coordinate is split off
through `s`. The identities above are elementary consequences of the
definition.
