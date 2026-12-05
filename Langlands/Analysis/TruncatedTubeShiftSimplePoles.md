# Moving an integral over a truncated tube across simple poles

The module `Langlands.Analysis.TruncatedTubeShiftSimplePoles` works in the namespace
`Langlands.Analysis`. It combines `Langlands.Analysis.LineBallSliceIntegral`, which slices a
region cut out by a ball into segments, with `Langlands.Analysis.VerticalSegmentShiftSimplePoles`,
which moves a vertical segment of integration across simple poles. The result moves an integral
over a region of the form `‖v(x) + t e‖ ≤ R` along the real direction of the variable `t`.

## Definition

Let `X` be a type, `E` a real inner product space, `v : X → E`, `e ∈ E` and `R ∈ ℝ`.

- `truncatedTube v e R` is the set `{(x, t) ∈ X × ℝ | ‖v x + t e‖ ≤ R}`.

For fixed `x` the points `t` of the tube form, up to a null set, the segment from
`lineBallLow (v x) e R` to `lineBallHigh (v x) e R` (module `LineBallSliceIntegral`), when
`e ≠ 0` and `R ≥ 0`. Below, `lo x` and `hi x` denote these two ends.

## Results

- `mem_truncatedTube`: `(x, t) ∈ truncatedTube v e R ↔ ‖v x + t e‖ ≤ R`.
- `measurableSet_truncatedTube`: if `X` is a measurable space, `E` carries its Borel
  σ-algebra and is second countable, and `v` is measurable, then the tube is measurable in
  `X × ℝ`.
- `setIntegral_truncatedTube_eq_integral_verticalSegmentIntegral`. Let `μ` be an s-finite
  measure on `X`, `e ≠ 0`, `R ≥ 0`, the tube measurable, `c ∈ ℝ` and `f : X → ℂ → ℂ`. If
  `(x, t) ↦ f x (c + t i)` is integrable on the tube for `μ × Lebesgue`, then
  `x ↦ verticalSegmentIntegral (f x) c (lo x) (hi x)` is `μ`-integrable and

  `∫_{tube} f x (c + t i) d(μ × Lebesgue)(x, t) = ∫_X verticalSegmentIntegral (f x) c (lo x) (hi x) dμ(x)`.

- `setIntegral_truncatedTube_sub_eq_indexedResidues`. In the same setting, let `b ≤ a`, let
  `P` be a finite index set, `q : P → X → ℂ` and `g : X → ℂ → ℂ`, and put
  `f x (s) = g x (s) / ∏_{h ∈ P} (s − q h x)`. Suppose that for `μ`-almost every `x`:
  - the points `q h x`, `h ∈ P`, are distinct;
  - `b < Re (q h x) < a` and `Im (q h x) ∉ {lo x, hi x}` for every `h ∈ P`;
  - `g x` is complex differentiable on the closed rectangle
    `{b ≤ Re s ≤ a, lo x ≤ Im s ≤ hi x}`.

  Suppose further that `(x, t) ↦ f x (a + t i)` and `(x, t) ↦ f x (b + t i)` are integrable
  on the tube, and that the horizontal edge integrals
  `E_top(x) = horizontalSegmentIntegral (f x) b a (hi x)` and
  `E_bot(x) = horizontalSegmentIntegral (f x) b a (lo x)` are `μ`-integrable. Then

  `i ∫_{tube} f x (a + t i) − i ∫_{tube} f x (b + t i)
     = 2πi ∫_X ∑_{h ∈ P, lo x < Im (q h x) < hi x} indexedPoleCoefficient (g x) P (q · x) h dμ(x)
       + (∫_X E_top dμ − ∫_X E_bot dμ)`,

  the tube integrals being taken for `μ × Lebesgue`. Here
  `indexedPoleCoefficient (g x) P (q · x) h = g x (q h x) / ∏_{h' ∈ P, h' ≠ h} (q h x − q h' x)`.
  Only the indices with `q h x` strictly inside the rectangle over `x` enter the sum. For each
  of them `g x` is holomorphic near `q h x`, because it is complex differentiable on the closed
  rectangle, and with the injectivity of `q · x` on `P` the coefficient is the residue of `f x`
  at `q h x` (a simple pole, or a removable singularity when `g x (q h x) = 0`). For an index
  whose point lies outside the rectangle the hypotheses say nothing about `g x` near that
  point, so the coefficient need not be a residue there; such indices do not occur in the sum.

## Proof

By `setIntegral_lineBall_eq_integral_intervalIntegral` (module `LineBallSliceIntegral`),
applied to the integrand `(x, t) ↦ f x (c + t i)`, the tube integral is the parameter integral
of the interval integrals `∫_{lo x}^{hi x} f x (c + t i) dt`, and these are integrable in `x`.
By definition these interval integrals are `verticalSegmentIntegral (f x) c (lo x) (hi x)`.
This is the first theorem. For the second, rewrite both tube integrals in this way, at `c = a`
and `c = b`. The resulting identity is
`integral_verticalSegmentIntegral_sub_eq_indexedResidues` (module
`VerticalSegmentShiftSimplePoles`), whose hypothesis `lo x ≤ hi x` is
`lineBallLow_le_lineBallHigh` and whose integrability hypotheses on the two vertical segment
integrals come from the first theorem.

## Origin

The module is internal and serves the contour shifts of Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). In §II.2, printed
pp. 646–647 (PDF pp. 43–44), they write `∫_D^T` for the integral over
`D ∩ {s : ‖Im s‖ ≤ 2T}`, where `‖·‖` is the usual norm. In §III.6, formula (3), printed p. 660
(PDF p. 57), such an integral over a space of parameters with fixed real part is moved in a
real direction, and the residue formula is applied (cited there as Langlands, 7.1). In
coordinates, a point of the domain is `λ + i(w + t e)`, with `w` in a complement of the real
direction `e`. Moving its real part from `λ + b e` to `λ + a e` passes through the points
`(λ + i w) + (σ + i t) e` with `b ≤ σ ≤ a`. The truncation `‖w + t e‖ ≤ 2T` is the tube of
this module with `X` the complement, `v x = x` and `R = 2T`. A meromorphic function `Φ` of the
parameter gives the family `f x (u) = Φ(λ + i x + u e)` of functions of one complex variable
`u = σ + i t`. A polar hyperplane `⟨α, s⟩ = c` with `⟨α, e⟩ ≠ 0` meets each line
`u ↦ λ + i x + u e` in one point `q x`, which gives one possible pole location for each
indexed hyperplane.

The horizontal-edge terms of the identity are taken at the computed heights `lo x` and `hi x`
for every parameter `x`. When the slice over `x` is nonempty, the two horizontal edges lie on
the boundary `‖w + t e‖ = 2T`. When the slice is empty, its discriminant is negative
(`lineBall_eq_Icc`), its square root is `0`, and `lineBallLow` and `lineBallHigh` take the same
value `−⟪e, v x⟫ / ‖e‖²`, so the two edge terms coincide and cancel pointwise in the difference
`E_top(x) − E_bot(x)`. The identity therefore keeps the signed difference of the two edge
integrals in general. MW count the boundary integrals among the errors of their relation
`=_T` (§II.2, p. 647): `a =_T b` means that `a − b = ∫_D c(s) φ(s) conj(φ'(γ(conj s))) ds` (with `conj`
complex conjugation) for a subvariety
`D` with a measure, the integral converging, `c` the restriction of a holomorphic function and
`γ ∈ GL(m, ℂ)`, such that `‖Im s‖ > T`, `‖Im γs‖ > T` on `D` and `Re s`, `Re γs` stay in a
compact set independent of `T`. That treatment depends on the form, convergence and support
conditions of MW's automorphic integrands and on their normalization of the measures; the
integrability hypotheses of this module do not supply it. This module keeps the edge terms
explicitly and does not estimate them. The choice of the complement and the normalization of
the measures are not part of this module.
