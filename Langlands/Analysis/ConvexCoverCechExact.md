# Exactness of the Čech complex of a convex open cover

This file proves `ConvexCoverCechExactStatement` (module
`Langlands.Analysis.ConvexCoverCechStatement`) as the theorem `convexCoverCechExact`. Let
`U : S → Set E` be a family of open convex subsets of a finite-dimensional real normed space
`E` whose union `X = ⋃ s, U s` is convex, and let `W` be a finite-dimensional real vector
space. Then every `0`-cocycle of the ordered Čech complex of `U` with coefficients `W` is
constant, and every cocycle of degree `p + 1` is the differential of a cochain of degree `p`.

The proof is the classical comparison of Čech and de Rham cohomology through the Čech–de Rham
double complex of the cover. The rows of the double complex are exact by a partition of
unity, and the columns are exact by the Poincaré lemma on convex open sets. Here the union
`X` is convex as well, so its de Rham cohomology vanishes in positive degree, and the zig-zag
through the double complex shows that the Čech complex is exact. No nerve theorem is used.

## Exterior derivatives on open sets

Differential `k`-forms on `E` with values in a real normed space `F` are functions
`E → E [⋀^Fin k]→L[ℝ] F`, with Mathlib's exterior derivative `extDeriv`. Smoothness means
`ContDiffOn ℝ ∞` on the relevant open set. The following facts are proved for any `E` and
`F`.

* `extDeriv_eq_of_eqOn`: forms that agree on an open set have the same exterior derivative
  there. `contDiffOn_extDeriv`: the exterior derivative of a form smooth on an open set is
  smooth there. `extDeriv_extDeriv_eqOn`: `d ∘ d = 0` on the open set (Mathlib's
  `extDeriv_extDeriv_apply`).
* `extDeriv_sub`, `extDeriv_const` (constant forms are closed) and `extDeriv_sum_zsmul`
  (the exterior derivative of an integer combination of forms differentiable at a point is
  the same combination of their exterior derivatives). They hold because `extDeriv` is the
  continuous linear map `alternatizeUncurryFinCLM` applied to the Fréchet derivative.
* `extDeriv_comp_add_right`: the exterior derivative commutes with translations.
* `exists_primitive_of_convex_open`: on an open convex set `V`, a smooth closed form of
  degree `k + 1` has a smooth primitive (`F` complete). If `V` is empty, `0` is a primitive.
  Otherwise choose `v ∈ V`, translate `V` to `V - v`, which contains `0`, and apply the
  Library theorem `exists_primitive_of_convex` (module `Langlands.Analysis.ConvexPoincare`)
  to the translated form. Then translate the primitive back.
* `eq_of_extDeriv_eq_zero_of_convex`: a smooth `0`-form whose exterior derivative vanishes on
  an open convex set is constant there. A `0`-form `α` is `x ↦ constOfIsEmpty (f x)` for the
  function `f x = α x Fin.elim0`, its value on the empty tuple. By Mathlib's
  `extDeriv_constOfIsEmpty`, the exterior derivative of `α` at `x` is
  `ofSubsingleton (fderiv f x)`, so `fderiv f` vanishes wherever it does. A function with
  vanishing derivative on a preconnected open set is constant
  (`IsOpen.is_const_of_fderiv_eq_zero`).

## The double complex

The cochains of bidegree `(n, k)` are functions `a : (Fin (n + 1) → S) → E → E [⋀^Fin k]→L[ℝ] F`
such that every `a τ` is smooth on the common part `cechInter U τ`. Two cochains are
identified when they agree on every common part, so all hypotheses and conclusions below
are `EqOn` statements on common parts. The horizontal differential is
`cechTupleDifferential` (module `Langlands.Analysis.SmoothCechComplex`), and the vertical
differential is `extDeriv` applied to each `a τ`.

* `contDiffOn_cechTupleDifferential`: the Čech differential of a smooth cochain is smooth.
  The common part of a tuple lies in that of each face.
* `cechTupleDifferential_eqOn`: the Čech differential respects agreement on common parts.
* `extDeriv_cechTupleDifferential`: the two differentials commute on common parts, that is,
  `d (δ a) = δ (d a)` there. The value `(δ a)(τ)` is an integer combination of the forms
  `a(τ₀, …, τ̂_j, …)`. Each of them is smooth on the common part of its face, an open set
  containing the common part of `τ`, so `extDeriv_sum_zsmul` applies.
* `SmoothCoverPartition.extDeriv_glue`: if `a` is a Čech `0`-cocycle of closed forms, then
  the glued form `P.glue a` (module `Langlands.Analysis.SmoothCechComplex`) is closed on
  `X`: on the open set `U s` it agrees with `a(s)` (`SmoothCoverPartition.glue_eqOn`), whose
  exterior derivative vanishes there.

## The zig-zag

Fix a smooth partition of unity `P` subordinate to the cover (`nonempty_smoothCoverPartition`;
this is where finite-dimensionality of `E` is used), and let `F` be complete.

**Row step** (`exists_cechRowPrimitive`). Fix `n` and `k`. Assume that every Čech cocycle
of closed `(k + 1)`-forms in Čech degree `n` is `d e` for a Čech cocycle `e` of `k`-forms.
Let `a` be a Čech cocycle of closed `k`-forms in Čech degree `n + 1`. Then `a = δ b` for a
cochain `b` of closed `k`-forms in Čech degree `n`. Proof:

1. Let `a' = P.homotopy a`. Then `a'` is smooth and `δ a' = a` on common parts
   (`SmoothCoverPartition.cechTupleDifferential_homotopy`).
2. The cochain `d a'` of `(k + 1)`-forms is closed (`d d = 0`). It is a Čech cocycle because
   `δ (d a') = d (δ a') = d a = 0`.
3. By the assumption, `d a' = d e'` for a Čech cocycle `e'` of `k`-forms.
4. Take `b = a' - e'`. Then `d b = 0` and `δ b = δ a' - δ e' = a`.

**Closed forms of positive degree** (`exists_cechPrimitive`). For every `n` and `k`, every
Čech cocycle `a` of closed smooth `(k + 1)`-forms in Čech degree `n` is `d e` for a Čech
cocycle `e` of smooth `k`-forms. The proof is by induction on `n`, for all `k` at once.

* `n = 0`: glue `a` to `g = P.glue a`, a closed smooth form on `X` that agrees with each
  `a(s)` on `U s`. Since `X` is open and convex, `g = d θ` on `X`
  (`exists_primitive_of_convex_open`). The constant cochain `e(s) = θ` has
  `(δ e)(s, t) = θ - θ = 0` and `d e = g = a` on each `U s`.
* `n + 1`: the row step, applied with the induction hypothesis in form degree `k + 1`, gives
  `a = δ g` for a cochain `g` of closed `(k + 1)`-forms in Čech degree `n`. Each common part
  is open and convex, so `g(τ) = d f(τ)` there for a smooth `f(τ)`
  (`exists_primitive_of_convex_open`). Take `e = δ f`. Then `δ e = δ δ f = 0`
  (`cechTupleDifferential_cechTupleDifferential`) and
  `d e = d (δ f) = δ (d f) = δ g = a` on common parts.

**Closed functions in Čech degree `0`** (`exists_const_of_cechZero`). A Čech `0`-cocycle `a`
of smooth `0`-forms with vanishing exterior derivative is a single constant on every common
part. If `X` is empty there is nothing to prove. Otherwise `P.glue a` is a smooth `0`-form
on the open convex set `X` with vanishing exterior derivative, hence constant
(`eq_of_extDeriv_eq_zero_of_convex`), and it agrees with each `a(τ)` on the common part of
`τ`.

## Constant coefficients

`cechExtendByZero U c` extends a cochain `c : CechSimplex U p → G` on the ordered nerve to
all tuples of indices, by zero on the tuples whose sets have no common point
(`cechExtendByZero_of_nonempty` evaluates it on the others).
`cechTupleDifferential_cechExtendByZero` proves that on the simplices of the nerve the Čech
differential of the extension is the extension of `cechDifferential U G p c`. The faces of
a simplex of the nerve are simplices of the nerve, so the extension by zero is never used
there.

## Proof of `convexCoverCechExact`

Let `m = finrank ℝ W` and `F = Fin m → ℝ`, a complete real normed space. The linear
equivalence `Φ : W ≃ₗ[ℝ] (E [⋀^Fin 0]→L[ℝ] F)` is the composite of the coordinate
isomorphism of a basis of `W` (`Module.finBasis`) with `constOfIsEmptyLIE`. It identifies `W`
with the constant `0`-forms. A Čech cochain `c` of degree `p` with coefficients `W` gives the
cochain `τ ↦ (x ↦ Φ (cechExtendByZero U c τ))` of `0`-forms in Čech degree `p`. It is
smooth and closed (`extDeriv_const`). If `c` is a cocycle, this cochain is a Čech cocycle on
common parts: at a point of the common part of a tuple `τ`, the tuple is a simplex `σ` of the
nerve, and by linearity of `Φ` and `cechTupleDifferential_cechExtendByZero` the Čech
differential there is `Φ (cechDifferential U W p c σ) = 0`.

* Degree `0`. If `c` is a `0`-cocycle, `exists_const_of_cechZero` gives a `0`-form `w` with
  `Φ (c σ) = w` for every simplex `σ` (evaluate at a point of its common part). So `c` is
  the constant `Φ.symm w`.
* Degree `p + 1`. If `c` is a `(p + 1)`-cocycle, the row step in form degree `0`
  (`exists_cechRowPrimitive`, with `exists_cechPrimitive` for Čech degree `p` as its
  hypothesis) gives a cochain `b` of smooth closed `0`-forms in Čech degree `p` whose Čech
  differential agrees with `Φ (c ·)` on common parts. Each `b(τ)` is constant on the open
  convex common part of `τ` (`eq_of_extDeriv_eq_zero_of_convex`). Define the `W`-valued
  cochain `b'(σ) = Φ.symm (b(σ)(x_σ))` for a chosen point `x_σ` of the common part of the
  simplex `σ`. For a `(p + 1)`-simplex `σ` with chosen point `x`, constancy gives
  `b(σ ∘ face j)(x_{face j}) = b(σ ∘ face j)(x)` for each face. So
  `cechDifferential U W p b' σ = Φ.symm ((δ b)(σ)(x)) = Φ.symm (Φ (c σ)) = c σ`.

The theorem is universe-polymorphic in the universes of `E`, `S` and `W`, as the statement
is. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.
