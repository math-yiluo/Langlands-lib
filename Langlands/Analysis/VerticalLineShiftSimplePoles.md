# Moving a vertical line of integration across simple poles

The module `Langlands.Analysis.VerticalLineShiftSimplePoles` works in the namespace
`Langlands.Analysis`.

- `verticalLineIntegral f c` is `∫ t : ℝ, f (c + t i)`, the integral of `f` along the vertical
  line with real part `c`, in the real variable `t`. The contour integral `∫ f(s) ds` along the
  upward line is `i · verticalLineIntegral f c`.
- `verticalLineIntegral_sub_eq_residues`. Let `b ≤ a`, let `S` be a finite set of points with
  `b < Re p < a`, and let `g` be complex differentiable on the closed strip
  `{b ≤ Re s ≤ a}`. Put `f(s) = g(s) / ∏_{p ∈ S} (s − p)`. Assume that `f` is integrable on the
  lines `Re s = a` and `Re s = b`, and that the integrals of `f` over the horizontal segments
  `[b, a] ± T i` tend to zero as `T → ∞`. Then
  `i · verticalLineIntegral f a − i · verticalLineIntegral f b = 2πi ∑_{p ∈ S} c_p`, where
  `c_p = simplePoleCoefficient g S p = g(p) / ∏_{v ∈ S, v ≠ p} (p − v)` is the residue of `f`
  at `p` (module `RectangleSimplePoles`).
- `tendsto_horizontalIntegral_zero`: if `‖f(x + h(T) i)‖ ≤ ε(T)` for `x` between `b` and `a` and
  all large `T`, with `ε(T) → 0`, then `∫_b^a f(x + h(T) i) dx → 0`. With `h(T) = T` and
  `h(T) = −T` this supplies the two horizontal hypotheses.
- `integral_verticalLineIntegral_sub_eq_residues`: the identity of
  `verticalLineIntegral_sub_eq_residues`, holding for almost every parameter `x` of a measure
  space with numerators `g x` and pole sets `S x`, integrates over the parameters when both line
  integrals are integrable in `x`.

## Proof

For `T` larger than every `|Im p|`, the rectangle with corners `b − T i` and `a + T i` contains
the poles in its interior. The rectangle formula `rectangleBoundaryIntegral_div_prod_sub` then
gives `2πi ∑ c_p` for its counterclockwise boundary integral. That boundary integral is the
bottom segment minus the top segment plus `i` times the right edge minus `i` times the left edge.
As `T → ∞` the two segments tend to zero by hypothesis. The two edge integrals over `[−T, T]`
tend to the line integrals by integrability (`intervalIntegral_tendsto_integral`). The
rectangle integral is eventually constant, so its limit is `2πi ∑ c_p`. The horizontal
criterion bounds the segment integral by `ε(T) |a − b|`. The family statement integrates the
pointwise identity.

## Source

This is the elementary contour shift behind formula (3) of Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)*, §III.6, p. 660 (PDF p. 57; `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). There the base
point of the contour moves along a segment on which the coordinate differences other than
those of the moving singleton stay constant. The residue formula (cited there as Langlands,
7.1) gives the contributions of the hyperplanes crossed. The decay of the integrand and the
integrability on the two lines are hypotheses here.
