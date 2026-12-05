# Haar measures on `GL_n(F)` modulo its centre from degree windows

The module `Langlands.BaseChange.CentralDegreeWindowMeasure` generalizes the window measure of
`Langlands.BaseChange.CentralQuotientWindowMeasure`. There the window is cut out by the
determinant order. Here it is cut out by an arbitrary homomorphism `w : G → ℤ` (written
multiplicatively, `w : G →* Multiplicative ℤ`) whose value on some scalar matrix is the width
of the window. The case used for cyclic automorphic induction is the module
`Langlands.BaseChange.NormDeterminantWindowMeasure`. For a finite extension `F/K` of local
fields it takes `w = ord_K ∘ N_{F/K} ∘ det` on `GL_n(F)` (`normDeterminantOrderHom`) and
defines `normDeterminantWindowMeasure` as the measure `centralDegreeWindowMeasure` below for
this `w`.

For `c ∈ ℤ` and `k ∈ ℕ`, `degreeWindow w k c` (module
`Langlands.BaseChange.CentralQuotientWindowMeasure`) is the set of `g` with
`c ≤ w(g) < c + k`.

## Translation invariance of window integrals

`setIntegral_degreeWindow_comp_mul_left`. Let `H` be a measurable group with measurable left
multiplication and `w : H →* Multiplicative ℤ` with `h ↦ w(h)` measurable. Let `k > 0` and
`s ∈ H` with `w(s) = k`. Let `μ` be a left invariant measure and `f : H → ℂ` with
`f(a g) = f(g)` for every power `a` of `s`. Then for every `h ∈ H`,

`∫_{degreeWindow w k 0} f(h g) dμ(g) = ∫_{degreeWindow w k 0} f(g) dμ(g)`.

Proof. Left translation by `h` carries `degreeWindow w k 0` onto `degreeWindow w k (w(h))`
(the Library's `degreeWindow_mul_left`), and preserves `μ`. So the left side is the integral
of `f` over `degreeWindow w k (w(h))`. Each window of width `k = w(s)` is a fundamental domain
for the action of the powers of `s` by left multiplication (the Library's
`isFundamentalDomain_degreeWindow`). The integral of an `s`-periodic function over a
fundamental domain does not depend on the domain (Mathlib's
`IsFundamentalDomain.setIntegral_eq`).

## Compactness of scalars with bounded determinant order

`exists_isCompact_scalar_of_abs_determinantOrder_le`. Let `F` be a nonarchimedean local field,
`n > 0`, `L ∈ ℕ` and `K ⊆ GL_n(F)` compact. There is a compact `B ⊆ F^×` such that
`a ∈ B` whenever `|ord_F det(a k)| ≤ L` for some `k ∈ K`, where `a k` is the product of the
scalar matrix `a` with `k`.

Proof. `|ord_F det|` is continuous with discrete values, so it is bounded by some `M` on `K`.
Since `ord_F det(a k) = n · ord_F(a) + ord_F det(k)` and `n ≥ 1`, the bound gives
`|ord_F(a)| ≤ M + L`. Take for `B` the finite union of the compact sets `ϖ^j O_F^×` with
`|j| ≤ M + L`, for a uniformizer `ϖ`.

## The window measure on the central quotient

With Borel measurable structures on `G = GL_n(F)` and on `G/Z`, `Z` the centre of `G`:

- `centralDegreeWindowMeasure F n w k μ` is the image in `G/Z` of the restriction of `μ` to
  `degreeWindow w k 0`. `centralDegreeWindowMeasure_apply` gives its value on a measurable
  set `A`: `μ(π⁻¹(A) ∩ degreeWindow w k 0)`, with `π : G → G/Z`.
- `centralDegreeWindowMeasure_isMulLeftInvariant`. Let `w` be continuous for the discrete
  topology on `ℤ`, `k > 0`, and let `s ∈ F^×` have `w(s) = k` as a scalar matrix. If `μ` is
  left invariant, so is the window measure. Proof: for `g ∈ G`, translating by `g` moves the
  window to `degreeWindow w k (w(g))`, and `π⁻¹(A)` is invariant under the powers of the
  scalar `s`. Two windows of width `k` then cut `π⁻¹(A)` in sets of equal measure (the
  Library's `measure_inter_degreeWindow_eq`).
- `centralDegreeWindowMeasure_isHaarMeasure`. Suppose in addition that `n > 0`, `μ` is a Haar
  measure, and `|ord_F det(g)| ≤ L` for every `g` in `degreeWindow w k 0`. Then the window
  measure is a Haar measure on `G/Z`. Proof: take a compact open subgroup `K₀` of `G`. The
  image of `K₀` in `G/Z` is a compact set with nonempty interior. Its measure is positive,
  because the window contains a neighbourhood of `1` in `K₀`. Its measure is finite: a point
  of `π⁻¹(π(K₀))` in the window is `a k` with `a` scalar and `k ∈ K₀`, so by the bound on
  `ord_F det` and the previous section `a` lies in a compact set `B`. The points therefore lie
  in the compact image of `B × K₀`. Mathlib's `Measure.isHaarMeasure_of_isCompact_nonempty_interior`
  concludes.

## Use

The module `Langlands.BaseChange.NormDeterminantWindowMeasure` applies these results with
`w = ord_K N_{F/K} det`. A windowed integral over `GL_n(F)` of a function invariant under the
powers of a scalar `s` with `w(s) = k` does not change under left translation. The image of the
windowed Haar measure in `GL_n(F)/F^×` is a Haar measure. Formal degrees of supercuspidal
representations can be taken for that measure.
