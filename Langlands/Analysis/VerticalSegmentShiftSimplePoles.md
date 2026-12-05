# Moving a vertical segment of integration across simple poles

The module `Langlands.Analysis.VerticalSegmentShiftSimplePoles` works in the namespace
`Langlands.Analysis`. It is the version, with the imaginary part restricted to a finite
interval, of the line shift in `Langlands.Analysis.VerticalLineShiftSimplePoles`: no decay of
the integrand is assumed, and the two horizontal edges of the rectangle stay in the formula.

## Definitions

- `verticalSegmentIntegral f c lo hi` is `∫_{lo}^{hi} f(c + t i) dt`, the integral of `f`
  along the vertical segment with real part `c` and imaginary parts in `[lo, hi]`, in the real
  variable `t`. The contour integral `∫ f(s) ds` along the upward segment is
  `i · verticalSegmentIntegral f c lo hi`.
- `horizontalSegmentIntegral f b a h` is `∫_b^a f(x + h i) dx`, the integral of `f` along the
  horizontal segment at height `h` from real part `b` to real part `a`.
- `indexedPoleCoefficient g P q h` is `g(q h) / ∏_{h' ∈ P, h' ≠ h} (q h − q h')` for a finite
  index set `P` and a map `q` from indices to points of `ℂ`. For `h ∈ P`, `q` injective on
  `P` and `g` holomorphic on a neighbourhood of `q h`, it is the residue of
  `g(s) / ∏_{h ∈ P} (s − q h)` at `q h`; that singularity is a simple pole when `g(q h) ≠ 0`
  and is removable when `g(q h) = 0`. Without these conditions the definition is only the
  displayed quotient: it reads `g` at the single point `q h`, so it says nothing about the
  behaviour of `g` near that point. In the residue formulas below it is used only for indices
  whose point `q h` lies strictly inside the rectangle, where `g` is holomorphic.

## Results

In the one-segment results, `b ≤ a`, `lo ≤ hi`, and the numerator `g` is complex
differentiable on the closed rectangle `R = {b ≤ Re s ≤ a, lo ≤ Im s ≤ hi}`. Write
`c_p = simplePoleCoefficient g S p = g(p) / ∏_{v ∈ S, v ≠ p} (p − v)` (module
`RectangleSimplePoles`).

- `simplePoleCoefficient_div_prod_of_disjoint`: for disjoint finite sets `S` and `T` and
  `p ∈ S`, the coefficient at `p` of `g(s) / ∏_{v ∈ T} (s − v)` with respect to the poles `S`
  equals the coefficient of `g` at `p` with respect to the poles `S ∪ T`.
- `verticalSegmentIntegral_sub_eq_residues`. Let `S` be a finite set of points with
  `b < Re p < a`, `Im p ≠ lo` and `Im p ≠ hi`, and put `f(s) = g(s) / ∏_{p ∈ S} (s − p)`. Then

  `i · verticalSegmentIntegral f a lo hi − i · verticalSegmentIntegral f b lo hi
     = 2πi ∑_{p ∈ S, lo < Im p < hi} c_p
       + (horizontalSegmentIntegral f b a hi − horizontalSegmentIntegral f b a lo)`.

  Only the poles inside the rectangle contribute residues. The other poles of `S` lie in the
  open strip `b < Re s < a` above or below the rectangle; their coefficients `c_p` do not
  appear.
- `simplePoleCoefficient_image`: if `q` is injective on `P` and `h ∈ P`, then
  `simplePoleCoefficient g (P.image q) (q h) = indexedPoleCoefficient g P q h`.
- `verticalSegmentIntegral_sub_eq_indexedResidues`: the same identity for poles `q h`,
  `h ∈ P`, with `q` injective on `P`, `b < Re (q h) < a`, `Im (q h) ≠ lo` and `Im (q h) ≠ hi`,
  the integrand `f(s) = g(s) / ∏_{h ∈ P} (s − q h)` and the residue sum
  `∑_{h ∈ P, lo < Im (q h) < hi} indexedPoleCoefficient g P q h`.
- `integral_verticalSegmentIntegral_sub_eq_residues`: the family version over a measure space
  `(X, μ)`, with numerators `g x`, pole sets `S x` and heights `lo x`, `hi x`. The hypotheses
  of `verticalSegmentIntegral_sub_eq_residues` are required for `μ`-almost every `x`. If the
  two vertical segment integrals and the two horizontal edge integrals are integrable in `x`,
  then

  `i ∫ V_a dμ − i ∫ V_b dμ = 2πi ∫ ∑_{p ∈ S x, lo x < Im p < hi x} c_p(x) dμ(x)
     + (∫ E_top dμ − ∫ E_bot dμ)`,

  where `V_c(x) = verticalSegmentIntegral f_x c (lo x) (hi x)`,
  `E_top(x) = horizontalSegmentIntegral f_x b a (hi x)`,
  `E_bot(x) = horizontalSegmentIntegral f_x b a (lo x)` and `c_p(x)` is the coefficient of
  `g x` with respect to `S x`. The integrability of the residue sums is not assumed: almost
  everywhere they are a linear combination of the four integrable functions.
- `integral_verticalSegmentIntegral_sub_eq_indexedResidues`: the family version for indexed
  poles `q h x`, `h ∈ P`, with `q · x` injective on `P` for almost every `x`.
- `integral_sum_filter_indexedPoleCoefficient`: suppose that for each `h ∈ P` the function
  equal to `indexedPoleCoefficient (g x) P (q · x) h` where `lo x < Im (q h x) < hi x`, and to
  `0` elsewhere, is integrable. Then the parameter integral of the residue sums is the sum over
  `h ∈ P` of the parameter integrals of these functions.

## Proof

The poles of `S` split into the inner poles, `lo < Im p < hi`, and the outer poles, which
have `Im p < lo` or `Im p > hi` because no pole lies at height `lo` or `hi`. The factors
`s − v` of the outer poles do not vanish on `R`, so `g(s) / ∏_{v outer} (s − v)` is complex
differentiable on `R`. The rectangle formula `rectangleBoundaryIntegral_div_prod_sub`, applied
to this numerator and the inner poles on the rectangle with corners `b + lo i` and `a + hi i`,
gives `2πi` times the sum of the inner coefficients. By
`simplePoleCoefficient_div_prod_of_disjoint` those coefficients are the coefficients `c_p`
with respect to all of `S`. The boundary integral is the bottom edge minus the top edge plus
`i` times the right edge minus `i` times the left edge, which rearranges to the identity.

The indexed version rewrites `∏_{h ∈ P} (s − q h)` as the product over the image `P.image q`
(`Finset.prod_image`) and the residue sum over the image as a sum over `P`
(`Finset.sum_image`, `simplePoleCoefficient_image`). The family versions integrate the
pointwise identity, which holds almost everywhere, and use the integrability of the four edge
integrals to split the integral of the linear combination.

## Source

The truncation follows Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS
22 (1989), §II.2, printed pp. 646–647 (PDF pp. 43–44;
`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). There, for a large real
`T`, `∫_D^T` denotes the integral over `D ∩ {s ∈ ℂ^m : ‖Im s‖ ≤ 2T}`. For two expressions
`a(φ, φ')` and `b(φ, φ')` in the test functions of §II.1, `a =_T b` means that `a − b` has the
form `∫_D c(s) φ(s) conj(φ'(γ(conj s))) ds`, with `conj` complex conjugation, where `D` is a
subvariety of `ℂ^m` with a measure, the integral is understood to converge, `c` is the restriction to `D` of a holomorphic function,
`γ ∈ GL(m, ℂ)`, and for `s ∈ D` one has `‖Im s‖ > T`, `‖Im γs‖ > T`, with `Re s` and `Re γs`
in a compact set independent of `T`. So the two norm inequalities are conditions on the error
domain `D`; convergence, the prescribed form of the integrand with a holomorphic coefficient,
and the `T`-independent compact bound on both real parts are also part of the definition.

The contour shift of §III.6, formula (3), printed p. 660 (PDF p. 57), moves the base point of
such a truncated integral along a segment and applies the residue formula (cited there as
Langlands, 7.1). In that application, the integrals over the part of the boundary where
`‖Im s‖ = 2T` are counted among the errors of `=_T`; this uses the source's hypotheses on its
automorphic integrands (their form `c(s) φ(s) conj(φ'(γ(conj s)))` and convergence) together with the
real-part bounds of the shift. The results of this module keep the two horizontal edge
integrals explicitly and give no criterion for the relation `=_T`.

In real-linear coordinates `s = s₀ + u e + L(w)`, with `s₀` and the direction of motion `e`
real and `w` running over a real parameter space, `‖Im s‖²` is a convex quadratic function of
`Im u` for fixed `w`, with positive leading coefficient. So for each `w` in the projection of
the truncated domain the slice is a nonempty closed interval of heights `lo(w) ≤ hi(w)` (a
single point when the line is tangent to the boundary sphere); for the other `w` the slice is
empty, and the family results, which require `lo ≤ hi` almost everywhere, are to be applied
over the parameters with nonempty slices. A complex affine hyperplane whose defining linear
form does not vanish on `e` meets each complex `u`-line in exactly one point, which gives a
possible pole location for each such hyperplane; that these points are distinct is the
injectivity hypothesis on `q` in the indexed results. This module states the one-variable
residue identity and its family version; the choice of coordinates and the estimates for the
edge integrals are not part of it.
