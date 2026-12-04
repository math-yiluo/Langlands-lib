# Cayley coordinates as an ultrametric group chart

Let `A` be finite-dimensional over `ℚ`, and let `F` be a complete ultrametric
nontrivially normed field that is a `ℚ`-algebra, for example `ℚ_p`. Let `x` be
a point of the similitude group over
`F` whose centralizer subalgebra in `F ⊗[ℚ] A` is commutative, and let
`b : Fin d → (F ⊗[ℚ] A) × F` be a basis of the tangent space of the ordinary
centralizer of `x`. The main theorem, `exists_isUltrametricGroupChart_cayley`,
says that on some closed ball of positive radius, the relation

> `g` is the Cayley point of `∑ i, a i • b i`

between coordinates `a : Fin d → F` (with the sup norm) and points `g` of the
centralizer is an ultrametric group chart (`IsUltrametricGroupChart`, in
`UltrametricChartVolume`). So small coordinate vectors have Cayley points,
different small coordinate vectors have different points, and products and
quotients of points deviate from sums and differences of coordinates
quadratically.

The hypotheses on `b` are spelled out: every `b i` is tangent, every tangent
vector is a combination of the `b i`, and only the trivial combination
vanishes.

## Linear facts

- `cayleyT_sub`, `cayleyS_sub` and `cayleyS_sub_one`: the Cayley coordinates
  `t` and `s` of `KottwitzCayleyGroupLaw` are affine in `z`.
- `ofCayley_sub_sub` and `ofCayley_sub_add` express
  `ofCayley τ c - ofCayley τ₁ c₁ ∓ ofCayley τ₂ c₂` through `τ - τ₁ ∓ τ₂` and
  `c - c₁ ∓ c₂ ± 1`.
- `isCentralizerTangent_id_iff` unfolds tangency for the identity twist.
  `isCentralizerTangent_id_sum` says that the tangent space is closed under
  linear combinations.

## The norm used in the estimates

`tensorNormedRing` puts a submultiplicative norm on `F ⊗[ℚ] A`. Choose a
`ℚ`-basis of `A`, extend scalars to an `F`-basis of `F ⊗[ℚ] A`, and take the
`ℓ^∞` operator norm of the matrix of left multiplication
(`NormedRing.induced` along `Algebra.leftMulMatrix`, which is injective).
`tensorNormedAlgebra` is the matching normed `F`-algebra structure. Both are
local instances. The space is complete because it is finite dimensional over
the complete field `F` (`FiniteDimensional.complete`). The norm only serves
the proof. The main theorem does not mention it.

## Estimates

The vector `z = (z₁, z₂)` has the product norm. Let `κ` (`kappa`) and `K`
(`devConst`) be the explicit constants of the module.

- `‖t‖ ≤ κ ‖z‖`, `‖s - 1‖ ≤ κ ‖z‖` and `‖s' - s‖ ≤ κ ‖z' - z‖`.
- If `‖w‖ ≤ 1/4` and `u (1 + w) = 1`, then `‖u‖ ≤ 2 ‖1‖`.
- Product: let `κ‖z‖ ≤ 1/2`, `κ‖z'‖ ≤ 1/2` and `u (1 + t t') = 1`. Then
  `‖ofCayley ((t + t') u) (s s') - z - z'‖ ≤ K ‖z‖ ‖z'‖`. Its coordinate part
  is `(t + t') u - t - t' = -(t + t') u t t'`, and its multiplier part is
  `s s' - s - s' + 1 = (s - 1)(s' - 1)`. When `u` is the two-sided inverse of
  `1 + t t'` used by the group law (`IsCayleyPoint.mul`), the vector
  `ofCayley ((t + t') u) (s s')` is the tangent vector of the product point
  `g g'`.
- Quotient: let `κ‖z‖ ≤ 1/2`, `κ‖z'‖ ≤ 1/2` and `u (1 - t t') = 1`. Then
  `ofCayley ((t' - t) u) (s⁻¹ s')` differs from `z' - z` by at most
  `K ‖z' - z‖ ‖z‖`. The parts are `(t' - t) u t t'` and
  `(s' - s)(1 - s) s⁻¹`. The two smallness bounds give `‖s⁻¹‖ ≤ 2` and
  `‖u‖ ≤ 2 ‖1‖`, which the bound needs. Without them the bound fails: over `ℚ₃`,
  for scalar points with `s = 3^N` and `z' = 0`, `‖z‖` stays bounded while the
  multiplier part has norm `3^N`. When
  `u` is the two-sided inverse of `1 - t t'` used by the group law
  (`IsCayleyPoint.inv` and `IsCayleyPoint.mul`), the vector
  `ofCayley ((t' - t) u) (s⁻¹ s')` is the tangent vector of `g⁻¹ g'`.

## The chart

`exists_isUltrametricGroupChart_cayley`: let `v(a) = ∑ i, a i • b i`. This
linear map is injective, so it has a linear left inverse `ℓ`. Both are
continuous, with operator norms `C_ℓ` and `C_v`. Choose `r > 0` so small that
`κ ‖v(a)‖` is at most `min(1/2, ‖2‖/4)` on the ball of radius `r`, and so
that `C_ℓ K C_v² r ≤ 1`. Then:

- Existence: for `‖a‖ ≤ r`, `‖t‖ ≤ 1/2`, so `1 - t` is a unit, and `s ≠ 0`.
  `exists_isCayleyPoint` gives a point in the centralizer.
- Injectivity: `s + s' ≠ 0` because `‖s - 1‖, ‖s' - 1‖ ≤ ‖2‖/4`.
  `IsCayleyPoint.eq_of_eq` gives `v(a) = v(a')`, and `ℓ` gives `a = a'`.
- Products: `1 + t t'` is invertible by the Neumann series
  (`Units.oneSub`). `IsCayleyPoint.mul` gives a tangent vector `v(w)` for
  `g g'`. Then `‖w - (a + a')‖ ≤ C_ℓ K ‖v(a)‖ ‖v(a')‖ ≤ ‖a'‖`.
- Quotients: `IsCayleyPoint.inv` and `IsCayleyPoint.mul` give a tangent vector
  `v(w)` for `g⁻¹ g'`. The quotient estimate gives
  `‖w - (a' - a)‖ ≤ ‖a' - a‖`.

The chart conditions only need the deviation to be at most the size of the
varying argument. The quadratic bound gives this on a small ball.
