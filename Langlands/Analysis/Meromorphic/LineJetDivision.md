# Division by a holomorphic function along complex lines

Module `Langlands.Analysis.Meromorphic.LineJetDivision` proves a division theorem for families
of functions depending holomorphically on a parameter in a finite-dimensional complex space. The
hypothesis is about the jets of the family along complex lines. The quotient is written as a
circle average and is, at every point, a finite combination of these jets. The module is used in
`Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction`, where the
hypothesis says that the constant term detects the vanishing of combinations of derivatives of a
regularized Eisenstein series.

It imports Mathlib and `Langlands.Analysis.Meromorphic.ImaginaryHyperplaneDivision`, from which
it uses `ImaginaryHyperplane.differentiableAt_circleAverage_comp_add` (a circle average
`x ↦ circleAverage (ζ ↦ g (x + ζ • V)) 0 ρ` of a function holomorphic near the circle is complex
differentiable).

## The line jets

`lineJet G ν e j : X → ℂ`, for `G : V → X → ℂ`, `ν e : V` and `j : ℕ`, is the function
`x ↦ iteratedDeriv j (fun t : ℂ => G (ν + t • e) x) 0`, the `j`-th derivative at `t = 0` of the
restriction of `G (·) x` to the complex line through `ν` in direction `e`. `V` is any complex
module here.

The name differs from `Langlands.Analysis.iteratedLineDeriv` (module
`Langlands.Analysis.SmoothIteratedFDerivSymm`), the iterated Fréchet derivative evaluated on a word
of directions. When `V` is a normed space and `ν ↦ G ν x` is holomorphic near `ν`, the chain rule
gives `lineJet G ν e j x = Langlands.Analysis.iteratedLineDeriv ℂ j (fun μ => G μ x) (fun _ => e) ν`;
this identity is a remark and is not proved in the module.

## Main theorem

`exists_lineJet_division`. Let `V` be a finite-dimensional complex normed space, `X` and `Y`
types, `W₁ ⊆ V` open, `ν₀ ∈ W₁`, and let

- `G : V → X → ℂ` and `Gc : V → Y → ℂ` be families with `ν ↦ G ν x` and `ν ↦ Gc ν y`
  holomorphic (`DifferentiableOn ℂ`) on `W₁` for every `x` and `y`;
- `a p : V → ℂ` be holomorphic on `W₁`, with `p` not identically zero near `ν₀`
  (`∃ᶠ ν in 𝓝 ν₀, p ν ≠ 0`);
- (`hdet`, detection) for every `μ ∈ W₁`, direction `e`, `N : ℕ` and `c : ℕ → ℂ`: if
  `∑ i < N, c i * lineJet Gc μ e i y = 0` for all `y`, then
  `∑ i < N, c i * lineJet G μ e i x = 0` for all `x`;
- (`hct`, divisibility of the companion) for every `y` a function `h` holomorphic on `W₁` with
  `a μ * Gc μ y = p μ * h μ` for `μ ∈ W₁`.

Then there are a neighbourhood `W` of `ν₀`, a family `H : V → X → ℂ` and a direction `e : V` such
that `ν ↦ H ν x` is holomorphic on `W` for every `x`, `p ν * H ν x = a ν * G ν x` for `ν ∈ W` and
all `x`, and for every `ν ∈ W` there are `N` and coefficients `c` with
`H ν x = ∑ i < N, c i * lineJet G ν e i x` for all `x`. The coefficients depend on `ν`
but not on `x`.

So `a • G` is divisible by `p` near `ν₀`, and the quotient lies, pointwise in `ν`, in the span of
the jets of `G` along one fixed direction.

## Proof

One complex variable (section `OneVariable`, namespace `LineJet`):

- `iteratedDeriv_mul_eq_sum`: the Leibniz rule, from Mathlib's `iteratedDeriv_fun_mul`.
- `iteratedDeriv_eq_zero_of_lt_and_ne_zero`: at a point `z` where the analytic function `P` is not
  identically zero, the derivatives of order below `k = analyticOrderNatAt P z` vanish and the
  `k`-th does not (from `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`).
- `iteratedDeriv_mul_eq_zero_of_lt`, `iteratedDeriv_mul_eq_of_forall_lt`: if the derivatives of
  `P` below order `k` vanish at `z`, those of `P * F` below order `k` vanish and
  `(P * F)⁽ᵏ⁾(z) = P⁽ᵏ⁾(z) F(z)`.
- `exists_analyticAt_eq_mul`: if the derivatives of `Φ` at `z` vanish below the order of `P`, then
  `Φ = P * g` near `z` with `g` analytic at `z` (write `Φ = (t - z)^k φ₁`, `P = (t - z)^k π₁`,
  `π₁ z ≠ 0`, and take `g = φ₁ / π₁`).

Restriction to lines (section `Slices`):

- `analyticAt_slice`: the restriction of a function holomorphic on an open set to a complex line
  is analytic.
- `lineJet_add_smul`: the jets at `ν + z • e` along `e` are the derivatives at `z` of
  the restriction to the line through `ν`.
- `exists_analyticAt_slice_eq_mul`: on the line through `ν` in direction `e`, at a point `z` with
  `ν + z • e ∈ W₁` where `t ↦ p (ν + t • e)` is not identically zero near `z`, the restriction of
  `G (·) x * a` is the restriction of `p` times a function analytic at `z`. Let `k` be the order of
  the restriction of `p` at `z` and `j < k`. By `hct`, the restriction of `Gc (·) y * a` is the
  restriction of `p` times an analytic function, so its `j`-th derivative at `z` vanishes. By the
  Leibniz rule this derivative is `∑ i ≤ j, c i * lineJet Gc (ν + z • e) e i y` with
  `c i = (j choose i) · (j - i)`-th derivative of the restriction of `a`; the coefficients are the
  same for the restriction of `G (·) x * a`. So `hdet` gives the vanishing of the `j`-th
  derivative of the restriction of `G (·) x * a`, and `exists_analyticAt_eq_mul` applies.

The theorem. Take a ball `ball ν₀ R ⊆ W₁` and a point `ν₂ ∈ ball ν₀ (R / 2)` with `p ν₂ ≠ 0`, and
set `e = ν₂ - ν₀`. The restriction `t ↦ p (ν₀ + t • e)` is analytic on the disc of radius `2` and
nonzero at `t = 1`. By the identity theorem and isolation of zeros it is nonzero in a
sufficiently small punctured neighbourhood of `0`. Choose `0 < ρ < 1` with
`p (ν₀ + ζ • e) ≠ 0` on the circle `|ζ| = ρ`. By compactness of that circle there is `δ ≤ R / 2`
with `p (ν + ζ • e) ≠ 0` for `ν ∈ ball ν₀ δ` and `|ζ| = ρ`. Put `W = ball ν₀ δ` and
`H ν x = circleAverage (ζ ↦ G (ν + ζ • e) x * a (ν + ζ • e) / p (ν + ζ • e)) 0 ρ`. It is
holomorphic in `ν` on `W` by `differentiableAt_circleAverage_comp_add`, applied to
`μ ↦ G μ x * a μ / p μ` on the open set `W₁ ∩ {p ≠ 0}`.

Values. Fix `ν ∈ W` and `x`; let `Φ(t) = G (ν + t • e) x * a (ν + t • e)` and
`P(t) = p (ν + t • e)` on the unit disc, where both are analytic. `P` is not identically zero near
any point of the disc, since it does not vanish on the circle `|t| = ρ`. By
`exists_analyticAt_slice_eq_mul`, at every point of the disc `Φ / P` agrees near the point,
outside it, with an analytic function. Hence `F = toMeromorphicNFOn (Φ / P) (ball 0 1)` (Mathlib's
normal form of a meromorphic function) is analytic on the disc and `Φ = P * F` there
(`MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds`). On the circle `F = Φ / P`, so the
mean value property (`DiffContOnCl.circleAverage`) gives `H ν x = F 0`. Then:

- `Φ(0) = P(0) F(0)`, i.e. `p ν * H ν x = a ν * G ν x`;
- with `k` the order of `P` at `0`, `Φ⁽ᵏ⁾(0) = P⁽ᵏ⁾(0) F(0)` and `P⁽ᵏ⁾(0) ≠ 0`, while by the
  Leibniz rule `Φ⁽ᵏ⁾(0) = ∑ i ≤ k, (k choose i) · A⁽ᵏ⁻ⁱ⁾(0) · lineJet G ν e i x` with
  `A(t) = a (ν + t • e)`. So `H ν x = ∑ i ≤ k, c i * lineJet G ν e i x` with
  `c i = (k choose i) · A⁽ᵏ⁻ⁱ⁾(0) / P⁽ᵏ⁾(0)`, independent of `x`.

## Provenance

Derived. The statement and its proof are standard one-variable complex analysis (isolated zeros,
analytic orders, removable singularities, the mean value property) applied on complex lines,
written for this module; they follow no particular source. The reduction to one variable along
lines avoids division theory in several variables (Weierstrass division), which Mathlib does not
contain.
