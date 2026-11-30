# Limits of polynomial exponential functions in coordinates

Module `Langlands.Analysis.PolynomialExponentialCoordinateLimit` proves three lemmas used to pass
to limits of polynomial exponential functions on a finite-dimensional real vector space that
carries no topology, such as the real cocharacter space `V T` of a torus.

## Declarations

- `isCompact_setOf_re_mem_im_le`: for a real linear map `φ : ℝʳ → V`, a finite set `A₀` of real
  linear forms on `V` and a function `bound : V → ℝ`, the set of continuous real linear maps
  `μ : ℝʳ → ℂ` with `Re μ = a ∘ φ` for some `a ∈ A₀` and `|Im μ(y)| ≤ bound(φ y)` for all `y` is
  compact in `ℝʳ →L[ℝ] ℂ`.
- `exists_polyExp_of_tendsto_on_cone`: assume
  `Langlands.Analysis.PolynomialExponentialLimitStatement` (Lapid's Lemma 1). Let `V` be a
  finite-dimensional real vector space, `A₀` a finite set of real linear forms, `bound : V → ℝ`,
  `l` a natural number, and `U = {v : c < a v for all a ∈ s}` for a finite set `s` of real linear forms
  and a real `c`. Suppose that each `f n` agrees on `U` with `∑_j P_j(v) e^{λ_j(v)}`, where every
  `λ_j` has real part in `A₀` and imaginary part bounded by `bound`, every `P_j` is a complex
  polynomial function of degree at most `deg_j` (`Langlands.Global.polynomialFunctions`), and
  `∑_j (deg_j + 1) ≤ l`; the representation may depend on `n`. If `f n v → g v` for every
  `v ∈ U`, then `g` agrees on `U` with a function of the same kind, with the same `A₀`, `bound`
  and `l`.
- `tendsto_integral_mul_conj_of_eLpNorm`: if `u n`, `u₀`, `v n`, `v₀` are square integrable,
  `‖u n − u₀‖₂ → 0` and `‖v n − v₀‖₂ → 0`, then `∫ u n · conj (v n) → ∫ u₀ · conj v₀`.

## Proofs

**Compactness.** The set is closed: it is the intersection of a finite union, over `a ∈ A₀`, of
sets defined by the equations `Re μ(y) = a(φ y)`, with the sets defined by the inequalities
`|Im μ(y)| ≤ bound(φ y)`, and each condition is closed because evaluation at `y` is continuous.
It is bounded: on the standard basis vectors `e_i`,
`|μ(e_i)| ≤ |Re μ(e_i)| + |Im μ(e_i)| ≤ ∑_{a ∈ A₀} |a(φ e_i)| + |bound(φ e_i)|`, and writing
`y = ∑_i y_i e_i` bounds the operator norm of `μ` by the sum of these numbers. A closed bounded
subset of the finite-dimensional space `ℝʳ →L[ℝ] ℂ` is compact.

**Limits on a cone.** Choose a linear isomorphism `φ : ℝʳ ≃ V` from a basis of `V`. If
`φ⁻¹(U)` is empty, then so is `U`, and the empty sum represents `g` on `U`. Otherwise
`φ⁻¹(U) = ⋂_{a ∈ s} {y : c < a(φ y)}` is a nonempty open subset of `ℝʳ`, since each `a ∘ φ` is a
continuous linear form. Let `A'` be the set of real linear maps `μ : ℝʳ → ℂ` with real part
`a ∘ φ` for some `a ∈ A₀` and imaginary part bounded by `bound ∘ φ`. Its image in `ℝʳ →L[ℝ] ℂ` is
the compact set of the first lemma. For each `n`, the function
`y ↦ ∑_j P_j(φ y) e^{λ_j(φ y)}` built from the representation of `f n` lies in `PE_{≤ l}(A')`
(`IsPolyExpWithin`), because the exponents `λ_j ∘ φ` lie in `A'` and the polynomial functions pull
back along linear maps (`Langlands.Global.polynomialFunctions_comp_linear`). On `φ⁻¹(U)` these
functions equal `f n ∘ φ` and converge to `g ∘ φ`. Lemma 1 gives a function `G` in
`PE_{≤ l}(A')` with `g ∘ φ = G` on `φ⁻¹(U)`. Writing `G = ∑_k Q_k e^{μ_k}` and composing with
`φ⁻¹` gives the representation of `g` on `U`: the exponents `μ_k ∘ φ⁻¹` have real parts in `A₀`
and imaginary parts bounded by `bound`, and the `Q_k ∘ φ⁻¹` are polynomial functions of the same
degrees.

**Inner products.** For square integrable `f`, `g`, the integral `∫ f · conj g` equals the inner
product `⟪g, f⟫` of their classes in `L²` (`MeasureTheory.L2.inner_def`, with the classes equal
to `f` and `g` almost everywhere). The distance between the classes of `u n` and `u₀` is the
extended-real norm `‖u n − u₀‖₂` converted to a real number (`MemLp.toLp_sub`, `Lp.norm_toLp`),
which tends to `0`; so the classes converge in `L²`, and the inner product is continuous.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed page
+ 9): §4, pp.315–316, the classes `PE_{≤ l}(A)` and Lemma 1, which Lapid applies in §7
(pp.324–325) to exponent sets of the form `A + B_ρ(i𝔞_0^*)` with `A` finite. The set `A'` above
generalizes this choice. When `bound` is `ρ` times a norm on `V`, the condition on the imaginary
parts defines, in coordinates, the closed ball of radius `ρ` for the dual norm, and `A'` is Lapid's
set. For a general function `bound`, the pointwise inequalities still define a compact set of
exponents in coordinates (the first lemma), which is all that Lemma 1 requires; such a set need not
be a ball (for `V = ℝ²` and `bound v = |v₁|`, the allowed imaginary parts form a segment). The lemma
on cones is the form of this application on the translated chambers on which Lapid's polynomial
exponential identities in `T` hold.
