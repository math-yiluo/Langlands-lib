# Nonvanishing of a direct global zeta continuation for a product test

The Lemma of Deligne, Kazhdan and Vignéras, *Représentations des
algèbres centrales simples p-adiques* (1984), B.1.e, printed pp. 80–81,
divides the global functional equations of two automorphic
representations, written with partial `L`-functions and products of local
`ε`-factors over a finite set of places. In the proof of Corollary 13.8 of
Godement and Jacquet, *Zeta Functions of Simple Algebras*, LNM 260
(1972), printed pp. 180–181, the global tests and coefficients are
products of local factors, and (13.8.1) expresses the completed
`L`-function as a finite sum of the resulting global zeta integrals. A
comparison carried out with individual global zeta integrals instead of
`L`-functions divides by one such integral, which must then be nonzero at
some point. This module supplies that input, which is derived here and
not taken from either source: for suitably chosen local factors, every
meromorphic continuation of the direct global zeta integral is analytic
and nonzero at some point. The argument uses the positivity of the
archimedean factor and dominated convergence on the finite norm-one locus.

## Setting

`A` is a central simple algebra over the number field `F`, with
`d = dim_F A`. `G = FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`
is its unit group scheme, `G∞` and `Gf` are the archimedean and finite
adelic groups of points of `G`, and `G(F_p)` is the group of points at
the finite place `p`. `F_p` is the completion at `p` with integers `𝒪_p`.

## Statement

`DivisionZetaDirectTestNonzeroStatement F A` asserts the following, and
`divisionZetaDirectTestNonzero` proves it with the hypotheses as explicit
arguments.

Data and hypotheses at the finite places:

- A finite set `S` of finite places, a natural number `r`, and for every finite
  place `p ∉ S` an `F_p`-algebra isomorphism
  `t p : F_p ⊗_F A ≃ M_{r+1}(F_p)`.
- Compact open subgroups `U p ⊆ G(F_p)` for all finite places `p`. The
  family `U` is uniformly integral (`IsUniformlyIntegral`): every regular
  function on `G` takes integral values on `U p` for almost all `p`.
  Every adelic point of `G` has its `p`-component in `U p` for all but
  finitely many `p`.
- For `p ∉ S`, `U p` is `integralOpenSubgroup A p r (t p)`, the
  preimage of `GL_{r+1}(𝒪_p)` under the chart of `t p`, and `t p (x)` is
  an integral matrix exactly when the coordinates of `x` in the base
  change of `Module.finBasis F A` lie in `𝒪_p`.
- For `p ∈ S`, a compact open set `C p ⊆ F_p ⊗_F A` of units containing
  `1`, and the local Schwartz–Bruhat test `φ p` equal to the indicator
  of `C p`.

Coefficients and archimedean tests:

- Local coefficients `c p : G(F_p) → ℂ` for all finite places and a
  continuous archimedean coefficient `α : G∞ → ℂ` with `α(1) = 1`.
  For `p ∉ S`, `c p = 1` on `U p`. For `p ∈ S`, whenever the unit of
  `F_p ⊗_F A` corresponding to `g ∈ G(F_p)` (`finiteZetaLocalValue`)
  lies in `C p`, both `c p (g) = 1` and the absolute value of the local
  reduced norm of `g` (`finiteReducedNormAbs`) is `1`.
- Schwartz tests `ΦR v` on `ℝ^d` at the real places and `ΦC v` on `ℂ^d`
  at the complex places. Their product
  `β = infiniteZetaTestProduct F A ΦR ΦC` on `G∞` takes only nonnegative
  real values, satisfies `β(1) = 1`, and `β(x) ≠ 0` implies
  `Re α(x) > 0`.

The global test and coefficient:

- `Φ` is the restricted tensor product test `restrictedTensor` on the
  adelic algebra, read in the scalar row coordinates `rowCoordinates F A`.
  Its archimedean factors are `ΦR` and `ΦC`, its factor at `p ∈ S` is
  `φ p` read in basis coordinates (`finiteZetaRowTest`), and outside `S`
  it is the indicator of the integral coordinates.
- `f` is continuous on the adelic points and equals
  `adelicCoefficientProduct F G c α`, that is,
  `f(a) = (∏_p c p (a_p)) · α(a_∞)`, a finite product in the sense of
  `finprod`.

Conclusion: if `Z` is a continuation of the zeta integral of `Φ` and `f`
in the sense of `IsZetaContinuation`, then there is a point `z` with `Z`
analytic at `z` and `Z(z) ≠ 0`. `IsZetaContinuation` requires `Z`
meromorphic on `ℂ`, analytic on `Re s > n` with `n` the reduced degree,
and equal there to the absolutely convergent integral of
`Φ(g) f(g) |Nrd g|^s` against the Library's Haar measure on the adelic
points.

The statement does not assert that such a `Z` exists. For arbitrary
continuous local coefficients the zeta integral need not converge on any
half-plane, and then no `Z` satisfies the hypothesis.

## Proof

Let `L p ⊆ G(F_p)`, for `p ∈ S`, be the preimage of `C p` under
`finiteZetaLocalValue`. It is open, compact and contains `1`
(`finiteZetaLocalValue_openEmbedding`,
`isCompact_finiteZetaLocalValue_preimage`). Let `T` be the test locus
`finiteZetaTestLocus F A S r t L` and `W` the unit locus
`finiteZetaUnitLocus F A S L U` in `Gf`. By
`finiteZetaUnitLocus_properties`, `W` is compact, open and contains `1`.

Write `f_fin(y) = f(y)` for `y ∈ Gf`, viewed as an adelic point with
trivial archimedean component. Then `f_fin = 1` on `W`, since every local
coefficient is `1` there and `α(1) = 1`. Put `b = 1_T · f_fin` and
`a = β · α`. By `finiteZetaTestLocus_coefficient`, `|Nrd(y)| ≤ 1`
whenever `b(y) ≠ 0`, and on `{|Nrd| = 1}` the function `b` is the
indicator of `W`. The function `b` is measurable because `f` is
continuous and `T` is closed (`measurableSet_finiteZetaTestLocus`).

For an adelic point with components `x ∈ G∞` and `y ∈ Gf`, the finite
components of the point are those of `y`, so `f = α(x) · f_fin(y)`.
`restrictedTensor_directZetaProduct` gives `Φ = β(x) · 1_T(y)` at the
corresponding adelic unit. Hence the integrand factors as
`Φ · f = a(x) · b(y)`. The function `a` is continuous, `a(1) = 1`, and
`Re a ≥ 0` everywhere: where `β(x) ≠ 0`, `β(x)` is a nonnegative real
number and `Re α(x) > 0`. `divisionZetaGlobalNonzero` applied to `a`, `b`
and `W` gives the nonzero analytic value of `Z`.
