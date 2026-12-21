# Polynomial approximants with polynomially bounded translate spaces

Lean module: `Langlands.Analysis.PolynomialTranslateApproximation`, namespace
`Langlands.Analysis`.

## Main theorem

`exists_polynomialTranslateApproximation` works with the following data.

- `X` is a Hausdorff topological space with a measurable structure in which open sets are
  measurable. `K` is any type, and `T : K → X → X` is any family of maps. In applications
  `X` is a group, `K` a subgroup, and `T k y = k⁻¹ * y`.
- `ι : X → (J → ℝ)` is continuous, with `J` finite. `κ : K → (M → ℝ)` is arbitrary, with
  `M` finite.
- For each `y` and each `j` there is a complex polynomial `Q y j` in the variables `M`, of
  total degree at most `D`, with `ι (T k y) j = (Q y j)(κ k)` for every `k`.
- `f = Φ ∘ ι` for a `C^∞` function `Φ : (J → ℝ) → ℂ`. Also `f` vanishes outside a compact
  set `S`, and `T k y ∈ S ↔ y ∈ S` for all `k` and `y`.

The conclusion has an exponent `d` that does not depend on the rate. In fact `d` is the
cardinality of `M`. For every `r : ℕ` the theorem gives `B, C ≥ 0`, functions
`a n : X → ℂ` and subspaces `E n` of `K → ℂ` with the following properties:

- each `a n` is measurable, and `a n = f` outside `S`;
- `‖f y - a n y‖ ≤ C / (n + 1)^r` for all `n` and `y`;
- each `E n` is finite-dimensional, with `dim E n ≤ B (n + 1)^d`;
- for every `y`, the function `k ↦ a n (T k y)` lies in `E n`.

## Auxiliary definitions and lemmas

These lie in the namespace `Langlands.Analysis.PolynomialTranslate`.

- `totalDegree_bind₁_le`: if every `Q i` has total degree at most `D`, then substituting
  them into `P` gives total degree at most `D * totalDegree P`. Expand `P` into monomials.
  Use `bind₁_monomial` and the bounds for products and powers.
- `evalCoordinates κ` is the linear map `P ↦ (k ↦ P(κ k))` from complex polynomials in
  `M` to `K → ℂ`. `coordinatePolynomials κ N` is the image of the polynomials of total
  degree at most `N`. It is finite-dimensional, being the image of the finite-dimensional
  space `restrictTotalDegree M ℂ N`.
- `finrank_restrictTotalDegree_le`: `restrictTotalDegree M ℂ N` has dimension at most
  `(N + 1)^card M`. Its monomial basis is indexed by exponent vectors of total degree at
  most `N`. Each entry of such a vector is at most `N`, so the vectors inject into
  `M → Fin (N + 1)`.
- `finrank_coordinatePolynomials_le` gives the same bound for `coordinatePolynomials κ N`.

## Proof

Since `S` is compact, `‖ι y‖ ≤ R` on `S` for some `R ≥ 1`, so every coordinate of `ι y`
lies in `[-R, R]`. Apply `smoothCoordinatePolynomialApproximation`, whose statement is
`SmoothCoordinatePolynomialApproximationStatement`, to `(x, t) ↦ Φ x`. Take the parameter
space `ℝ` with the compact parameter set `{0}`, the radius `R` and the exponent `r`. This
gives `C ≥ 0` and polynomials `P n` of total degree at most `card J * n`. On the box they
satisfy `‖Φ x - P n (x)‖ ≤ C / (n + 1)^r`.

Put `a n = 1_S · (P n ∘ ι)`. This is measurable because `P n ∘ ι` is continuous and the
compact set `S` is closed. On `S` the error is the polynomial approximation error at `ι y`.
Off `S`, both `f` and `a n` vanish.

Fix `y`. If `y ∉ S`, then `T k y ∉ S` for every `k`, and the translate family is zero.
Suppose `y ∈ S`. Then `T k y ∈ S` and

`a n (T k y) = P n (ι (T k y)) = P n ((Q y j)(κ k))_j = (bind₁ (Q y) (P n))(κ k)`.

The substituted polynomial has total degree at most `D * (card J * n)`. Hence the family lies
in `E n = coordinatePolynomials κ (D * card J * n)`. Its dimension is at most

`(D card J n + 1)^card M ≤ (D card J + 1)^card M · (n + 1)^card M`.

So `B = (D card J + 1)^card M` and `d = card M`.

## Provenance

This is a derived lemma with no separate literature source. It combines the Library's
uniform polynomial approximation of smooth functions on a box with the elementary count of
monomials of bounded degree. In the archimedean translate estimate, `ι` is a finite system of
real coordinates of the group, and `κ` is the same system restricted to the compact subgroup.
