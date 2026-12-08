# Charts with a strong derivative at zero in basis coordinates

Let `F` be a normed field and `C` an associative `F`-algebra with a finite basis
`b : Module.Basis ι F C`. The coordinates of `v ∈ C` are `b.equivFun v ∈ ι → F`
with the sup norm. Write `|v|` for `‖b.equivFun v‖`.

The module provides a calculus for the hypothesis of
`exists_unitMeasure_chartImage_eq` and `exists_eq_smul_unitMeasure` (in
`IdentityDerivativeChartVolume`), and verifies the hypothesis for the Cayley
map and for the Cayley chart of a similitude group.

## The predicate

`HasChartDerivative b f L`, for `f : C → C` and an `F`-linear map
`L : C →ₗ[F] C`, says that there are `r > 0` and `K ≥ 0` with

`|(f v - f w) - L (v - w)| ≤ K · max(|v|, |w|) · |v - w|`

for all `v, w` with `|v|, |w| ≤ r`. This is strict differentiability at `0`
with derivative `L` and a quadratic modulus. `HasChartDerivative.iff_id`
records that for `L = id` this is literally the chart hypothesis of
`IdentityDerivativeChartVolume`.

## Bounds

- `exists_norm_linearMap_pi_le`: a linear map `(ι → F) → (κ → F)` satisfies
  `‖f a‖ ≤ A ‖a‖` with `A = ∑ i, ‖f (Pi.single i 1)‖`.
- `exists_norm_equivFun_linearMap_le`: every linear endomorphism `L` of `C`
  satisfies `|L v| ≤ A |v|` for some `A ≥ 0`.
- `HasChartDerivative.exists_norm_sub_le`: near `0`,
  `|f v - f 0| ≤ B |v|`. Take `w = 0` in the definition and bound `L v`.
- `HasChartDerivative.exists_norm_le`: near `0`, `|f v|` is bounded.
- `exists_isUnit_one_add_linearMap`: over an ultrametric field, for a linear map
  `Λ : (κ → F) → C` there is `r > 0` with `1 + Λ a` a unit whenever `‖a‖ ≤ r`. Combine the
  bound `|Λ a| ≤ A ‖a‖` with `isUnit_one_add_of_norm_equivFun`.

## Closure properties

- `HasChartDerivative.affine`: `v ↦ c + L v` has derivative `L`, with
  `K = 0`. `HasChartDerivative.const` is the case `L = 0`.
- `HasChartDerivative.add`: derivatives add.
- `HasChartDerivative.mul`: `v ↦ f v * g v` has derivative
  `X ↦ Lf X * g 0 + f 0 * Lg X`. With `d = v - w`, the remainder is
  `Lf d (g v - g 0) + (f v - f w - Lf d) g v + (f w - f 0) Lg d + f w (g v - g w - Lg d)`
  (an identity in any ring, checked by `noncomm_ring`). Each term is bounded
  by a constant times `max(|v|, |w|) |d|`, using the multiplication bound
  `exists_norm_equivFun_mul_le` and the bounds above.
- `HasChartDerivative.inverse`: over an ultrametric field, if `f 0 = 1` then
  `v ↦ Ring.inverse (f v)` has derivative `-L`. Near `0`, `f v = 1 + u` with
  `u` small, so `f v` is a unit (`isUnit_one_add_of_norm_equivFun`) and left
  multiplication by its inverse preserves `|·|` (`norm_equivFun_one_add_mul`).
  Writing `g = Ring.inverse ∘ f`, one has `g v - g w = g v (f w - f v) g w`, and
  `(g v - g w) + L d = (1 - g v) L d g w + L d (1 - g w) - g v (f v - f w - L d) g w`.
  Here `|1 - g v| = |f v - f 0| ≤ B |v|`.
- `HasChartDerivative.comp_linearMap`: `v ↦ f (P v)` has derivative `L ∘ P`
  for a linear map `P`.
- `HasChartDerivative.of_linearMap_eq` and `HasChartDerivative.congr_of_eqOn`:
  the derivative may be replaced by an equal linear map, and the function by
  one that agrees with it on a coordinate box around `0`.
- `HasChartDerivative.of_injective`: let `j : D → C` be an injective linear map
  from an algebra `D` with basis `bD`. Suppose that near `0`,
  `j (φD v) = f (j v)`, and that `j ∘ LD = L ∘ j`. If `f` has derivative `L`
  for `b`, then `φD` has derivative `LD` for `bD`. In coordinates `j` is an
  injective linear map `(κ → F) → (ι → F)`. It has a linear left inverse
  (`LinearMap.exists_leftInverse_of_injective`), so the two coordinate norms
  are comparable on `D`. With `D = C` and `j = id`, this is the change of
  basis. With `D` a subalgebra preserved by `f`, it restricts a chart to `D`.

## The Cayley map and the similitude chart

Assume `2 ≠ 0` in `F` and that the norm of `F` is ultrametric.

- `cayleyMap v = (1 + v/2) · Ring.inverse (1 - v/2)`.
  `hasChartDerivative_cayleyMap`: it has derivative the identity. The
  derivative of the product is `X/2 + X/2 = X` by `mul`, `affine` and
  `inverse`.
- `similitudeCayley`, on `P × F` for an `F`-algebra `P`, sends `(Z, t)` to
  `((1 + t/2) · cayleyMap (Z - t/2), (1 + t/2)²)`. This is the Cayley point of
  `IsCayleyPoint` (in `KottwitzOrbitalCentralizer`), read in an algebra whose
  last factor carries the multiplier. `hasChartDerivative_similitudeCayley`:
  it has derivative the identity for every basis of `P × F`.

  The proof writes the chart as
  `(1, 0) · (S v · cayleyMap (Y v)) + (0, 1) · (S v · S v)` with
  `S v = 1 + t/2`, a scalar of `P × F`, and `Y v = (Z - t/2, 0)`.
  `fst_ring_inverse_mk_one` shows that the first component of
  `Ring.inverse (a, 1)` is `Ring.inverse a`, whether or not `a` is a unit, so
  `cayleyMap_mk_zero_fst` identifies the first component of
  `cayleyMap (y, 0)` with `cayleyMap y`. The derivative is
  `(1, 0)·(S'(v) + Y v) + (0, 1)·(2 S'(v))`, where `S'(v) = t/2`. This equals
  `(Z, 0) + (0, t) = (Z, t)`.

## Haar measures on a group isomorphic to the units

`exists_map_eq_smul_unitHaarOfAdditive`: let `F` be a proper ultrametric field, `C` carry its
module topology, `μ` be an additive Haar measure on `C`, and `φ` be a chart with `φ 0 = 1` and
`HasChartDerivative b φ LinearMap.id`. Let `Θ : H ≃ₜ* Cˣ` be an isomorphism of topological
groups. Then for all sufficiently small `ρ > 0` and every Haar measure `mH` on `H`,

`mH.map Θ = (mH (Θ⁻¹ S_ρ) / μ X_ρ) • unitHaarOfAdditive C μ`,

where `X_ρ` is the coordinate box of radius `ρ` and `S_ρ` the set of units `φ v` with
`v ∈ X_ρ`. The image `mH.map Θ` is a Haar measure (`ContinuousMulEquiv.isHaarMeasure_map`), so
`exists_eq_smul_unitMeasure` applies. Since `Θ` is a measurable equivalence,
`(mH.map Θ) S_ρ = mH (Θ⁻¹ S_ρ)`. In applications `H` is a centralizer, `Θ` comes from a
splitting of the group, and `Θ⁻¹ S_ρ` is a Cayley box.

## Origin

These are the standard rules of differential calculus (sum, product,
inverse and chain rules), in the strict form at a point that the volume
computation of `IdentityDerivativeChartVolume` needs. The coordinate norm of a
finite basis replaces an operator norm, so the field need not be complete. The
Cayley chart with multiplier is the chart that `KottwitzOrbitalCentralizer`
uses to normalize centralizer Haar measures by a tangent volume.
