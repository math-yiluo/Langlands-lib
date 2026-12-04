# Counting forms that vanish along holomorphic parametrizations

Module `Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension`, namespace
`Langlands.Analysis.SeveralComplex`. It imports Mathlib and
`Langlands.Analysis.SeveralComplex.HigherOrderSchwarz` (Schwarz's lemma of
order `n` and the polynomials `diagonalPolynomial`).

The module compares the homogeneous forms that vanish along two holomorphic
parametrizations of subsets of a space mapped to complex projective space:

- along a parametrization `σ : ℂᵗ → Y` whose image is the image of a compact
  set, the forms of degree `k` vanishing on the image are cut out by at most
  `C (k + 1) ^ t` linear conditions, with `C` independent of `k`;
- along a parametrization `τ : ℂˢ → Y` with injective differential in one
  chart, there are `(m + 1) ^ s` forms of degree `s m` that stay linearly
  independent modulo the forms vanishing on the image of `τ`;
- hence, if every homogeneous form vanishing on the image of `σ` vanishes on
  the image of `τ`, then `s ≤ t`.

Geometrically, the comparison says that the Zariski closure of the image of
`σ` (for instance the image of a compact complex torus of dimension `t`)
contains no immersed holomorphic piece of dimension greater than `t`; the
module states this only in the form of the three results below.

## Ratio coordinates

`ProjectiveRatioSystem Y n` is a structure on a type `Y` with fields

- `chart : Fin (n + 1) → Set Y` and `ratio : Fin (n + 1) → Fin (n + 1) → Y → ℂ`;
- `exists_mem_chart`: every point lies in some chart;
- `ratio_self`: `ratio j j y = 1` for `y ∈ chart j`;
- `ratio_mul`: `ratio j l y * ratio l i y = ratio j i y` for `y ∈ chart j` and
  `y ∈ chart l`;
- `mem_chart_of_ratio_ne_zero`: if `y ∈ chart j` and `ratio j l y ≠ 0`, then
  `y ∈ chart l`.

It abstracts a map `φ : Y → ℙⁿ(ℂ)`: `chart j` is the locus where the
homogeneous coordinate `xⱼ` of `φ y` is nonzero, and `ratio j i y = xᵢ / xⱼ`
there. Outside `chart j` the values of `ratio j i` are not constrained.

`vanishing T` (for `T : Set Y`) is the submodule of polynomials `P` in the
`n + 1` variables `X 0, …, X n` such that
`eval (fun i => ratio j i y) P = 0` for every `y ∈ T` and every chart `j`
containing `y`. For a homogeneous `P` this is the vanishing of the form `P` at
the homogeneous coordinates of the points of `T`: by `eval_ratio_eq_pow_mul`
below, vanishing in one chart containing `y` gives vanishing in all of them.

## Results

### Auxiliary facts

- `eval_smul_of_isHomogeneous`: a homogeneous polynomial `P` of degree `k` in
  finitely many variables satisfies `eval (a • x) P = a ^ k * eval x P`.
- `analyticAt_eval`: a polynomial in functions `E → ℂ` that are analytic at
  `z` is analytic at `z`.
- `ProjectiveRatioSystem.mem_vanishing`: the defining property of `vanishing`.
- `ProjectiveRatioSystem.eval_ratio_eq_pow_mul`: for `P` homogeneous of degree
  `k` and `y` in the charts `j` and `l`,
  `eval (ratio j · y) P = ratio j l y ^ k * eval (ratio l · y) P`.
- `ProjectiveRatioSystem.exists_chart_norm_ratio_le_one`: every point lies in a
  chart in which all its ratio coordinates have norm at most `1` (the chart of a
  homogeneous coordinate of maximal modulus).
- `ProjectiveRatioSystem.exists_closedBall_chart`: let `σ : (Fin t → ℂ) → Y`
  have open preimages `σ ⁻¹' chart j` and ratio coordinates
  `w ↦ ratio j i (σ w)` analytic at every `z` with `σ z ∈ chart j`. Then every
  `z` is the centre of a closed ball of positive radius mapped by `σ` into one
  chart `j`, on which all `‖ratio j i (σ w)‖ ≤ 2`.

### Upper bound

`ProjectiveRatioSystem.exists_kernel_le_vanishing`. Let `σ : (Fin t → ℂ) → Y`
satisfy the hypotheses of `exists_closedBall_chart`, and let `K` be a compact
subset of `Fin t → ℂ` such that every value `σ z` equals `σ z'` for some
`z' ∈ K`. Then there is a finite set `u` of points of `Fin t → ℂ` such that for
every `k` there is a `ℂ`-linear map
`T : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] (u × (Fin t → Fin (k + 1)) → ℂ)` with:
every `P` homogeneous of degree `k` with `T P = 0` lies in
`vanishing (Set.range σ)`. The target of `T` has dimension
`card u * (k + 1) ^ t`.

Proof. Choose for every `z` a ball as in `exists_closedBall_chart`, with chart
`j(z)` and radius `R(z)`, and let `u` be finitely many centres whose half
balls (radius `R(a) / 2`) cover `K`. For a centre `a` let
`F_{P,a}(w) = eval (ratio j(a) · (σ w)) P`, analytic on the ball around `a`.
The map `T` sends `P` to the coefficients, at the exponent vectors `d` with
entries at most `k`, of `diagonalPolynomial t m` applied to the `m`-th iterated
derivative of `F_{P,a}` at `a`, where `m = ∑ d i`. This is linear in `P`
(`iteratedFDeriv_add_apply`, `iteratedFDeriv_const_smul_apply`). Every exponent
vector of total degree `m ≤ k` has entries at most `k`, so `T P = 0` makes the
diagonal Taylor terms of `F_{P,a}` at `a` of all orders `m ≤ k` vanish
(`eval_diagonalPolynomial`, `isHomogeneous_diagonalPolynomial`).

Let `M` be the largest of the maxima of `‖F_{P,a}‖` over the closed half balls,
attained at a centre `a₀` and a point `w₀` of its half ball. A point `x` of the
full ball around `a` has `σ x = σ z'` with `z'` in `K`, hence in the half ball
around some centre `b`; by `eval_ratio_eq_pow_mul` and the bound `2` on the
ratio coordinates in the ball around `a`,
`‖F_{P,a}(x)‖ = ‖ratio j(a) j(b) (σ x)‖ ^ k * ‖F_{P,b}(z')‖ ≤ 2 ^ k * M`.
Schwarz's lemma of order `k + 1` on the ball of radius `R(a)`
(`norm_le_mul_div_pow_of_iteratedFDeriv_eq_zero`) then gives
`‖F_{P,a}‖ ≤ 2 ^ k * M * (1 / 2) ^ (k + 1) = M / 2` on the half ball. At
`(a₀, w₀)` this reads `M ≤ M / 2`, so `M = 0`. Every point of the image of `σ`
is `σ z'` with `z'` in a half ball, where `F_{P,b}` vanishes, and
`eval_ratio_eq_pow_mul` transfers the vanishing to every chart containing the
point.

### Lower bound

`ProjectiveRatioSystem.exists_linearIndependent_mod_vanishing`. Let
`τ : (Fin s → ℂ) → Y`, `z₀ : Fin s → ℂ` and a chart `j₀` such that `τ w ∈ chart j₀`
for all `w` near `z₀`, every `w ↦ ratio j₀ i (τ w)` is analytic at `z₀`, and
`v = 0` whenever `fderiv ℂ (fun w => ratio j₀ i (τ w)) z₀ v = 0` for all `i`.
Then for every `m` there are polynomials `f d`, indexed by
`d : Fin s → Fin (m + 1)` and homogeneous of degree `s * m`, such that
`∑ d, c d • f d ∈ vanishing (Set.range τ)` forces `c = 0`.

Proof. The ratio coordinates `ρ w = (ratio j₀ i (τ w))ᵢ` have at `z₀` the
strict derivative `D` (`AnalyticAt.hasStrictFDerivAt`, `hasStrictFDerivAt_pi`),
which is injective by hypothesis; let `L` be a linear left inverse of `D`
(`LinearMap.exists_leftInverse_of_injective`). Then `G = L ∘ ρ` has strict
derivative the identity at `z₀`, and the inverse function theorem
(`HasStrictFDerivAt.map_nhds_eq_of_equiv`) shows that `G` maps neighbourhoods
of `z₀` onto neighbourhoods of `G z₀`. Let `λ l` be the linear form with
`eval x (λ l) = (L x) l` and put
`f d = (∏ l, λ l ^ d l) * X j₀ ^ (s * m - ∑ l, d l)`, homogeneous of degree
`s * m` because each `d l ≤ m`. On `chart j₀` the variable `X j₀` evaluates to
`ratio j₀ j₀ = 1`, so `f d` evaluates at `τ w` to `∏ l, (G w) l ^ d l`. If
`∑ c d • f d` vanishes on the image of `τ`, the polynomial
`Q = ∑ d, c d • X^d` in `s` variables vanishes on a neighbourhood of `G z₀`,
hence on a product of open discs, so `Q = 0` (`MvPolynomial.funext_set`) and
every coefficient `c d` vanishes.

### Comparison

`ProjectiveRatioSystem.le_of_vanishing_le`. Let `σ : (Fin t → ℂ) → Y` satisfy
the hypotheses of the upper bound and `τ : (Fin s → ℂ) → Y` those of the lower
bound. If every homogeneous `P` (of any degree) in `vanishing (Set.range σ)`
lies in `vanishing (Set.range τ)`, then `s ≤ t`.

Proof. Suppose `t < s` and take `m = card u * s ^ t`, with `u` from the upper
bound in degree `s * m`. The images under `T` of the `(m + 1) ^ s` forms of the
lower bound are linearly independent: a relation `T (∑ c d • f d) = 0` puts the
homogeneous form `∑ c d • f d` into `vanishing (Set.range σ)`, hence into
`vanishing (Set.range τ)`, so `c = 0`. Comparing with the dimension of the
target (`LinearIndependent.fintype_card_le_finrank`) gives
`(m + 1) ^ s ≤ card u * (s m + 1) ^ t ≤ card u * s ^ t * (m + 1) ^ t = m (m + 1) ^ t`,
while `(m + 1) ^ s ≥ (m + 1) ^ t * (m + 1)`; this is impossible.

## Provenance

The counting argument is the one of Siegel's theorem that the meromorphic
functions on a compact connected complex manifold of dimension `n` have
transcendence degree at most `n`: Schwarz's lemma of high order, applied on
finitely many balls covering a compact set, bounds the number of independent
conditions for a form of degree `k` to vanish by `C (k + 1) ^ t`, while an
immersed parametrization of dimension `s` supports about `k ^ s` independent
forms. The abstraction `ProjectiveRatioSystem`, the formulation with explicit
linear maps instead of dimensions of quotient spaces, and the statements above
are internal to the Library; the proofs are self-contained derivations from
Mathlib.
