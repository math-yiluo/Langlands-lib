# Smooth Čech cochains of an open cover

This file sets up the Čech side of the Čech–de Rham double complex of an open cover of an
open subset of a real normed space, and proves that its rows are exact. It is used by
`Langlands.Analysis.ConvexCoverCechExact`, which proves the exactness of the Čech complex of
a convex open cover (`ConvexCoverCechExactStatement`).

## Tuples of indices

For a family of sets `U : S → Set X` and a tuple `τ : Fin m → S`, `cechInter U τ` is the
common part `U (τ 0) ∩ ⋯ ∩ U (τ (m - 1))`. The basic facts are:

* `mem_cechInter`, `mem_cechInter_cons` (the common part of `(t, τ)` is `U t ∩ cechInter U τ`)
  and `cechInter_const_one` (the common part of the one-term tuple `(t)` is `U t`);
* `cechInter_subset_face`: the common part of a tuple lies in the common part of each face;
* `cechInter_subset_iUnion`: the common part of a nonempty tuple lies in `⋃ s, U s`;
* `isOpen_cechInter` and `convex_cechInter`: finite intersections of open (convex) sets are
  open (convex).

Cochains are functions on **all** tuples of indices, `(Fin (n + 1) → S) → G`, not only on
those whose sets have a common point. `cechTupleDifferential G a` is the alternating face
differential

  `(δ a)(s₀, …, s_{n+1}) = ∑ⱼ (-1)ʲ a(s₀, …, ŝ_j, …, s_{n+1})`.

When the values are functions on a space, only the restriction of `a τ` to the common part
of `τ` matters. Every face of a tuple with a common point again has a common point, so
restricted to the tuples whose sets meet, this is the ordered Čech complex `cechDifferential`
of `Langlands.Analysis.ConvexCoverCechStatement`. The comparison is
`cechTupleDifferential_cechExtendByZero` in `Langlands.Analysis.ConvexCoverCechExact`.

* `cechTupleDifferential_apply_apply` evaluates the differential of a cochain of functions
  at a point, and `cechTupleDifferential_sub` is additivity.
* `cechTupleDifferential_cechTupleDifferential` proves `δ ∘ δ = 0`. Index the terms of
  `δ (δ a)(τ)` by pairs `(b, c)`: the term `(b, c)` first deletes vertex `b` of `τ` and then
  vertex `c` of the resulting face, with sign `(-1)^(b + c)`. For `b ≤ c` the term `(b, c)`
  is paired with the term `(c + 1, b)`. By the simplicial identity for `Fin.succAbove`
  (the private lemma `succAbove_succAbove_of_le`) both delete the same two vertices of `τ`,
  and their signs `(-1)^(b + c)` and `(-1)^(c + 1 + b)` are opposite. The map
  `(b, c) ↦ (c + 1, b)` is a bijection from the pairs with `b ≤ c` onto the pairs with
  `b > c`, so the sum is zero.
* `cechTupleDifferential_cons` expands the differential at a tuple `(t, τ)` along its first
  vertex:
  `(δ a)(t, τ) = a(τ) - ∑ⱼ (-1)ʲ a(t, τ₀, …, τ̂_j, …, τ_n)`. It uses `cons_succAbove_zero` and
  `cons_succAbove_succ`, which identify the faces of `(t, τ)`.
  `cechTupleDifferential_cons_one` is the case of a `0`-cochain: `(δ a)(t, s) = a(s) - a(t)`.

## A smooth partition of unity indexed by the cover

`SmoothCoverPartition U` is a family `toFun : S → E → ℝ` of functions on a real normed
space `E`, with conditions imposed at the points of the union `⋃ s, U s` only:

* each `toFun t` is smooth (`C^∞`) at every point of the union (`contDiffAt`);
* at a point of the union outside `U t`, the function `toFun t` vanishes on a neighbourhood
  (`eventuallyEq_zero`); this is the subordination to the cover;
* every point of the union has a neighbourhood that meets the support of only finitely many
  of the functions (`locallyFinite`);
* the functions sum to `1` at every point of the union (`sum_eq_one`, a `finsum`).

`nonempty_smoothCoverPartition` constructs such a family for an open cover `U` of an open
subset of a finite-dimensional real normed space. The union `X` is an open subset of `E`,
hence a smooth manifold modelled on `E`. It is locally compact and second countable, so it
is σ-compact. Mathlib's `SmoothPartitionOfUnity.exists_isSubordinate` gives a smooth
partition of unity on `X` indexed by `S` and subordinate to the open cover by the sets
`X ∩ U t`, in the sense that the topological support of the `t`-th function lies in
`X ∩ U t`. Extending each function by zero outside `X` gives the family. The four
conditions transfer through the open embedding `X → E`:

* smoothness by `contMDiffAt_subtype_iff` and `contMDiffAt_iff_contDiffAt`;
* vanishing near points outside `U t` from the support condition (`notMem_tsupport_iff_eventuallyEq`),
  because the open embedding carries neighbourhoods in `X` to neighbourhoods in `E`;
* local finiteness from the local finiteness on `X`, through the image of a neighbourhood;
* the sum condition from the corresponding property on `X`.

For such a partition `P`:

* `eq_zero_of_notMem`: `P.toFun t x = 0` at points `x` of the union outside `U t`;
* `finite_support`: at a point of the union only finitely many `P.toFun t x` are nonzero;
* `finsum_smul_eq_sum` and `sum_toFun_eq_one` rewrite `finsum`s against the partition as
  finite sums over these indices;
* `contDiffAt_finsum_smul`: the combination `∑ᶠ t, P.toFun t • g t` is smooth at a point
  `x` of the union if each `g t` with `x ∈ U t` is smooth at `x`. Near `x` the `finsum` is
  a finite sum by local finiteness. The terms with `x ∈ U t` are smooth products, and the
  terms with `x ∉ U t` vanish near `x`.

## The homotopy and the exactness of the rows

For a normed space `G` and a cochain `a` of `G`-valued functions on `(n + 2)`-tuples,
`P.homotopy a` is the cochain on `(n + 1)`-tuples

  `(K a)(τ)(x) = ∑ᶠ t, φ_t(x) • a(t, τ)(x)`,

where `φ_t = P.toFun t`. For a `0`-cochain `a`, `P.glue a` is the function
`x ↦ ∑ᶠ t, φ_t(x) • a(t)(x)` on `E`.

* `contDiffOn_homotopy`, `contDiffOn_glue`: if every `a τ` is smooth on the common part of
  `τ` and the sets are open, then `K a` is smooth on common parts, and `P.glue a` is
  smooth on the union. At a point `x` of the common part of `τ` with `x ∈ U t`, the point
  lies in the common part of `(t, τ)`, which is open, so `a(t, τ)` is smooth at `x`.
* `cechTupleDifferential_homotopy`: if `δ a` vanishes on every common part, then `δ (K a)`
  agrees with `a` on every common part. Let `x` be in the common part of `τ`. For every `t`,

    `φ_t(x) • a(τ)(x) = ∑ⱼ (-1)ʲ φ_t(x) • a(t, τ₀, …, τ̂_j, …)(x)`.

  If `x ∈ U t`, this is the cocycle identity at `(t, τ)` expanded by
  `cechTupleDifferential_cons` and multiplied by `φ_t(x)`. If `x ∉ U t`, both sides are
  zero because `φ_t(x) = 0`. Summing over the finitely many `t` with `φ_t(x) ≠ 0`, using
  `∑ φ_t(x) = 1` and exchanging the two finite sums, gives `a(τ)(x) = (δ (K a))(τ)(x)`.
* `glue_eqOn`: if `a` is a `0`-cochain whose differential vanishes on common parts, then
  `P.glue a` agrees with `a(τ)` on the common part of `τ`. At `x ∈ U t ∩ U(τ)` the cocycle
  condition gives `a(t)(x) = a(τ)(x)`. Where `x ∉ U t` the coefficient `φ_t(x)` vanishes,
  so the sum is `(∑ φ_t(x)) • a(τ)(x) = a(τ)(x)`.

So the Čech complex of smooth functions on the common parts of an open cover is exact in
positive degree, and its `0`-cocycles are restrictions of smooth functions on the union.
These are the rows of the Čech–de Rham double complex. The same construction applies
verbatim to cochains of differential forms, since `G` is an arbitrary real normed space.
