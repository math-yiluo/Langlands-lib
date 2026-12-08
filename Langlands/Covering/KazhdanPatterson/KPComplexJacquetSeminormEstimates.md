# Estimates for the seminorm bound of the Jacquet integral

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`), on `GL_{n+1}(ℂ)`.

## Corners of a box of exponents

`corner lo hi b` is the corner of the box `∏_l [lo l, hi l]` selected by `b : Fin (n+1) → Bool`
(`hi l` where `b l` holds, `lo l` otherwise), extended by `0` beyond `n`.

- `norm_sphericalMajorant_iwasawa`: `|sphericalMajorant (n+1) t (diag(a) u κ)| =
  ∏_l |a_l|^{2(t_l + n/2 - l)}` (from `normCov_sphericalMajorant` and
  `sphericalMajorant_unitary'`).
- `norm_sphericalMajorant_le_corners`: if `lo ≤ t ≤ hi` coordinatewise, then
  `|sphericalMajorant (n+1) t x| ≤ ∑_b |sphericalMajorant (n+1) (corner lo hi b) x|`. At
  `x = diag(a) u κ`, take the corner with `hi l` where `|a_l| ≥ 1` and `lo l` where `|a_l| < 1`;
  each factor `|a_l|^{2(t_l + …)}` is at most the corresponding factor of that corner.
- `isStrictlyDominant_corner`: if `lo ≤ hi` and `hi (l+1) < lo l` for `l < n`, every corner is
  strictly dominant.

## The Jacquet integral is bounded by the supremum on `U(n+1)`

- `norm_jac_le`: `|jac φ| ≤ ∫ |φ|`, since the phase has modulus one.
- `norm_jac_nPic_le`: let `h` be in the principal series of `kpComplexCharacterFamily k s` with
  `|h| ≤ C` on `U(n+1)`, and let the real parts of `s` lie in a box `[lo, hi]` with
  `hi (l+1) < lo l`. Then

  `|jac (nPic h)| ≤ C · ∑_b ∫ |nPic (sphericalMajorant (n+1) (corner lo hi b))|`.

  By `norm_le_sphericalMajorant_of_normCov`, `|h| ≤ C · |sphericalMajorant (Re s)|`, and the
  previous section bounds the majorant by the corner majorants, which are integrable
  (`integrable_nPic_sphericalMajorant`). The right side depends on the box and not on `s`.

## The identity theorem on a convex open set

`eqOn_of_differentiableOn_convex`: let `V ⊆ ℂ^{n+1}` be open and convex, and `f`, `g` holomorphic
on `V`. If they agree near a point `p ∈ V`, they agree on `V`. For `q ∈ V`, restrict to the complex
line `z ↦ p + z (q - p)`. The set `T` of `z` with `p + z (q - p) ∈ V` is open and convex in `ℂ`;
the one-variable functions are analytic on `T` (Mathlib `DifferentiableOn.analyticOnNhd`) and
agree near `0`, so they agree at `1` (Mathlib `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`).

## Finite sums over lists

`differentiableOn_list_sum` and `norm_list_sum_le`: holomorphy and the triangle inequality for
sums `∑_{a ∈ l} f a` over lists.
