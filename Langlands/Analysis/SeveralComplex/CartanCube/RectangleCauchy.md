# The Cauchy integral formula on rectangles

Module `Langlands.Analysis.SeveralComplex.CartanCube.RectangleCauchy`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

For `f : ℂ → E` with `E` a complex normed space and `z w : ℂ`, `rectIntegral f z w` is the
integral of `f` over the boundary of the closed rectangle with opposite corners `z` and `w`. It is
written as the alternating sum of four interval integrals, exactly as in Mathlib's Cauchy–Goursat
theorem `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`, so that
theorem applies to it directly; the orientation is counterclockwise when `z.re < w.re` and
`z.im < w.im`. The module proves the Cauchy integral formula for rectangles, which is used to
build the Cauchy kernels of the Cousin splitting (`Cousin`) and of the Runge approximation
(`Runge`).

## Results

- `rectIntegral f z w` and `rectBoundary z w` (the union of the four closed sides). Basic
  lemmas: `rectBoundary_subset` (the boundary lies in the closed rectangle),
  `not_mem_rectBoundary` (a point of the open rectangle is not on the boundary),
  `rectIntegral_congr` (the integral only depends on `f` on the boundary), the integrability of
  a function continuous on the boundary along each side (`intervalIntegrable_bottom`,
  `_top`, `_right`, `_left`), and linearity (`rectIntegral_add`, `rectIntegral_sub`,
  `rectIntegral_smul_const`).
- `integral_mul_inv_eq_log_sub`: `∫ y in a..b, d * (y * d + c)⁻¹ = log (b * d + c) - log (a * d + c)`
  when the segment `y ↦ y * d + c`, `y ∈ [a, b]`, stays in the slit plane.
- `rectIntegral_inv_sub` (**winding number one**). If `z.re < u.re < w.re` and
  `z.im < u.im < w.im`, then `rectIntegral (fun ζ => (ζ - u)⁻¹) z w = 2πi`.
- `rectIntegral_smul_inv_sub` (**Cauchy integral formula on a rectangle**). Let `E` be complete,
  `z.re < u.re < w.re` and `z.im < u.im < w.im`. If `f` is continuous on the closed rectangle
  `[[z.re, w.re]] ×ℂ [[z.im, w.im]]` and complex differentiable on the open rectangle
  `Ioo z.re w.re ×ℂ Ioo z.im w.im`, then
  `rectIntegral (fun ζ => (ζ - u)⁻¹ • f ζ) z w = (2πi) • f u`.

## Proofs

- Winding number: each side is evaluated with `integral_mul_inv_eq_log_sub`, the fundamental
  theorem of calculus for a principal logarithm `log (±(ζ - u))`, the sign chosen so that the
  side stays in the slit plane. Summing the four sides, the corner values cancel and the integral
  equals `(log D - log (-D)) - (log A - log (-A))`, with `A = z - u` and
  `D = z.re + w.im·i - u`. Since `D` has positive imaginary part, `log D - log (-D) = iπ`;
  since `A` has negative imaginary part, `log A - log (-A) = -iπ`. Equivalently, the
  integral is the sum of the two terms `log D - log (-D)` and `log (-A) - log A`, each
  equal to `iπ`, which gives `2πi`.
- Cauchy formula: the difference quotient `dslope f u` is continuous on the closed rectangle and
  differentiable off the countable set `{u}`, so Mathlib's Cauchy–Goursat theorem gives
  `rectIntegral (dslope f u) z w = 0`. On the boundary, `(ζ - u)⁻¹ • f ζ = dslope f u ζ +
  (ζ - u)⁻¹ • f u`, and the winding number computation finishes the proof.
