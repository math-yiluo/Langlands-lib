# Cartan's Theorem B on regular complex chart opens

`ComplexChartCartanTheoremBStatement` is the following proposition. Let `Y` be
a scheme over `Spec ℂ`, let `c : PointChart Y d` be a regular chart at the
complex points of `Y`, and let `U` be an open set of `complexPoints Y`
contained in the source of `complexPointChart c`. Suppose `U` is
holomorphically convex (`IsComplexHolomorphicallyConvex U`). Then for every
coherent sheaf of modules `F` over `complexHolomorphicRingsOn Y U` and every
`q ≥ 1`, the cohomology `H^q(U, F)` is zero. Here `H^q` is
`ordinaryCohomology (TopCat.of U) ℂ q` applied to the sheaf of complex vector
spaces underlying `F`, and zero means `IsZero` in `ModuleCat ℂ`. Lean writes
the degree as `q + 1` with `q : ℕ`.

This file states the theorem and does not prove it.

## Definitions

- `complexHolomorphicHull U K`, for a set `K` of points of `U`, is the set of
  points `x` of `U` such that for every scalar holomorphic function `f` on `U`
  (an element of `complexHolomorphicSections Y U`) and every real `b`, if
  `‖f y‖ ≤ b` for all `y ∈ K`, then `‖f x‖ ≤ b`.

  For nonempty `K` this set equals the set of `x` with
  `|f(x)| ≤ sup_{y ∈ K} |f(y)|` for all `f`, with the supremum taken in
  `[0, ∞]`. If the supremum is infinite, no real `b` bounds `f` on `K`, and
  neither condition says anything about `f`. If it is finite, the reals `b`
  with `‖f y‖ ≤ b` for all `y ∈ K` are exactly the reals `b ≥ sup_K |f|`.

  For empty `K` every real `b` satisfies the condition on `K` vacuously. The
  constant function `f = 1` with `b = 0` then rules out every point, so the
  hull of `∅` is empty. The same constant function shows that the comparison
  with the supremum also gives the empty set for `K = ∅`, under the convention
  `sup ∅ = 0` for the nonnegative quantities `|f(y)|`.
- `IsComplexHolomorphicallyConvex U` says that the holomorphic hull of every
  compact subset of `U` is compact. Compactness is taken in the subspace `U`.
- `complexHolomorphicRingsOn Y U` is the restriction of the scalar holomorphic
  ring sheaf `complexHolomorphicRings Y` to the topological space `U`, by
  Mathlib's `TopologicalSpace.Opens.sheafRestrict`. Its sections over an open
  `V` of `U` are the holomorphic functions on the image of `V` in
  `complexPoints Y`. A module over this ring sheaf needs to be defined only on
  `U`, so the statement applies to coherent modules on `U` that need not
  extend to `complexPoints Y`.
- `complexAnalyticModuleOnToComplexSheaf Y U` makes a sheaf of modules `F` over
  `complexHolomorphicRingsOn Y U` into a sheaf of complex vector spaces on `U`.
  First, Mathlib's `SheafOfModules.forgetToSheafModuleCat` at the terminal open
  of `U` makes each `F(V)` a module over the holomorphic functions on all of
  `U`, acting through restriction to `V`. Then
  `Langlands.Sheaf.RestrictScalarsSheaf.functor` restricts scalars along the
  map sending a complex number to the constant function. The constant
  functions are taken in `complexHolomorphicSections Y W`, where the image `W`
  of the terminal open of `U` is `U` itself as an open set of
  `complexPoints Y`. The functor `complexAnalyticModuleToComplexSheaf` (module
  `ProjectiveSpaceAnalyticCohomologyFiniteness`) is built in the same way on
  all of `complexPoints Y`.
- Coherence is `Stacks.SheafOfModules.IsCoherent` (Stacks Project, Tag 01BV).
  It says that `F` is of finite type and that, over every open set, the kernel
  of every map from a finite free module to `F` is of finite type.

## The source theorem

H. Cartan, *Faisceaux analytiques sur les variétés de Stein*, Séminaire Henri
Cartan 4 (1951–1952), exposé 18, §4, printed p. 18-7, states Théorème B (in
translation):

> Let `X` be a Stein manifold, or a compact subset of a Stein manifold equal to
> its envelope, and let `F` be a coherent analytic sheaf on `X`. Then the
> cohomology modules `H^q(X, F)` vanish for every integer `q ≥ 1`.

`ComplexChartCartanTheoremBStatement` is the case where `X` is a Stein
manifold, namely the open set `U`. It has no counterpart of the second case,
compact sets equal to their envelope. The proof is in exposé 19 of the same
seminar.

Cartan defines coherence in exposé 18, §1, Definition 1 (printed p. 18-2).
There a coherent analytic sheaf on `X` is one that is locally isomorphic to a
quotient `O^p / R` with `R` a coherent subsheaf of `O^p`. On a complex
manifold this agrees with the Stacks Project's definition, because the
structure sheaf is coherent by Oka's theorem. Exposé 18 uses this theorem in
§1, Proposition 1. The Lean statement takes `H^q(U, F)` to be the right derived
functors of global sections on sheaves of complex vector spaces.

## The Stein conditions in a regular chart

Exposé 18, §4, printed p. 18-6, refers to the definition of Stein manifolds in
exposé 9. It recalls condition (α), which says that the H-envelope of every
compact set is compact. The same page recalls the H-envelope of a compact set
`K` of a complex manifold `E`: the set of points `x` of `E` with
`|f(x)| ≤ sup_{y ∈ K} |f(y)|` for every holomorphic function `f` on `E`.
H. Cartan, *Théorie de la convexité (II)*, Séminaire Henri Cartan 4
(1951–1952), exposé 9, introduces the H-envelope in §1 (printed p. 9-1) and
condition (α) in §2 (printed p. 9-2). Condition (β), that holomorphic functions
on `E` separate points, comes in §3 (printed p. 9-4). §4, Definition 2
(printed p. 9-5) defines a Stein manifold as a complex manifold that is a
countable union of compact sets and satisfies (α′), (β) and

- (γ): every point of `E` has a system of local coordinates made of
  holomorphic functions on `E`.

The same page notes that every countable union of compact sets satisfying (α),
(β) and (γ) is a Stein manifold. In the situation of the statement the
conditions read as follows.

- `complexPointChart c` maps its source homeomorphically onto an open subset of
  `ℂ^d`. On this source, `isComplexAnalyticAt_iff_of_complexPointChart`
  (module `ComplexHolomorphicChartGerms`) identifies the Library's holomorphic
  germs (`IsComplexAnalyticAt`) with germs of functions analytic in the chart
  coordinates. So `U` with `complexHolomorphicRingsOn Y U` is the complex
  manifold of dimension `d` given by the open image of `U` in `ℂ^d`, with its
  sheaf of holomorphic functions. In particular `U` is a countable union of
  compact sets.
- (β) and (γ) hold automatically. The `d` coordinate functions
  `y ↦ complexPointChart c y i` are analytic in the coordinates, so they are
  holomorphic functions on `U`. They separate points because the chart is
  injective on its source, and they form a system of local coordinates at
  every point of `U`.
- (α) is the hypothesis `IsComplexHolomorphicallyConvex U`, since
  `complexHolomorphicHull U K` is the H-envelope of `K` in `E = U` for every
  compact `K` (see Definitions).

Hence a holomorphically convex open in the source of a regular chart is a
Stein manifold in Cartan's sense, and the statement is Theorem B for it.

## Use

By Theorem B, `H^1(U, R) = 0` for a coherent subsheaf `R` of a sheaf `G` on
such an open. The long exact cohomology sequence then shows that every global
section of `G / R` lifts to a global section of `G`. This is exposé 18, §5,
Corollary 2 (printed p. 18-8).

## Sources

- `cartan-1951-52-seminaire-expose-18-stein`: H. Cartan, *Faisceaux analytiques
  sur les variétés de Stein*, Séminaire Henri Cartan 4 (1951–1952), exposé 18,
  file
  `H. Cartan - Faisceaux analytiques sur les varietes de Stein (Seminaire Henri Cartan 1951-52, expose 18).pdf`,
  SHA-256 `750b33ff7f82bc35358693a73793a92ceb7159fddd72a615b8cffc731f7958d1`.
  Printed page 18-p is PDF page p + 1. Cited: §1 Definition 1 and Proposition 1
  (printed p. 18-2), §4 (printed pp. 18-6 and 18-7), §5 Corollary 2 (printed
  p. 18-8).
  [Numdam](https://www.numdam.org/item/SHC_1951-1952__4__A18_0/)
- `cartan-1951-52-seminaire-expose-9-convexite-ii`: H. Cartan, *Théorie de la
  convexité (II)*, Séminaire Henri Cartan 4 (1951–1952), exposé 9, file
  `H. Cartan - Theorie de la convexite (II) (Seminaire Henri Cartan 1951-52, expose 9).pdf`,
  SHA-256 `3119e6d1faebbc72146bf916fa867db064d0f3414d0c91dac412e4a545f55cb5`.
  Printed page 9-p is PDF page p + 1. Cited: §1 (printed p. 9-1), §2 (printed
  p. 9-2), §3 (printed p. 9-4), §4 Definition 2 (printed p. 9-5).
  [Numdam](https://www.numdam.org/item/SHC_1951-1952__4__A9_0/)
- `cartan-1951-52-seminaire-expose-19-stein-proof`: H. Cartan, *Faisceaux
  analytiques sur les variétés de Stein : démonstration des théorèmes
  fondamentaux*, Séminaire Henri Cartan 4 (1951–1952), exposé 19, file
  `H. Cartan - Faisceaux analytiques sur les varietes de Stein - demonstration des theoremes fondamentaux (expose 19).pdf`,
  SHA-256 `c0ef7ba59cfa32cc1fe6604baeffa1e5d95aa8b525a63a896f188813d02a68fd`:
  the proof of Theorems A and B.
  [Numdam](https://www.numdam.org/item/SHC_1951-1952__4__A19_0/)
