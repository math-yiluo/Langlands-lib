# Closure of a span of functions for pointwise convergence

Module `Langlands.Analysis.PointwiseSpanClosure`.

## Statement

`Langlands.Analysis.mem_closure_span_iff_finsupp S F`: for an arbitrary type `X`, a set
`S` of functions `X → ℂ` and a function `F : X → ℂ`, the function `F` lies in the
closure of `Submodule.span ℂ S` for the product topology on `X → ℂ` (the topology of
pointwise convergence) exactly when every finitely supported `a : X →₀ ℂ` with
`∑ₓ a(x) s(x) = 0` for all `s ∈ S` also has `∑ₓ a(x) F(x) = 0`.

This is the standard description of closed subspaces of `ℂ^X`. The continuous linear
functionals for the product topology are the finite linear combinations of evaluations.
By the Hahn–Banach separation theorem, the closure of a subspace is the common kernel of
the continuous functionals that vanish on it.

## Proof

- *Forward direction.* The functional `v ↦ ∑ₓ a(x) v(x)` is built as a finite sum of
  the continuous projections `ContinuousLinearMap.proj x`. It vanishes on `S`, hence on
  the span of `S` by `Submodule.span_induction`. Its zero set is closed, so by
  `closure_minimal` it also vanishes on the closure.
- *Reverse direction.* The Library's
  `Langlands.Analysis.mem_topologicalClosure_of_forall_complex_annihilator` reduces
  membership in the closure to the vanishing of every continuous complex functional `ℓ`
  that annihilates the span. The product topology on `X → ℂ` is the topology induced by
  the evaluations. By Mathlib's `LinearMap.mem_span_iff_continuous`, `ℓ` therefore lies
  in the span of the evaluations `LinearMap.proj x`. `Finsupp.mem_span_range_iff_exists_finsupp`
  then writes `ℓ` as `v ↦ ∑ₓ a(x) v(x)` for some `a : X →₀ ℂ`, and the hypothesis
  applies to this `a`.

No algebraic structure on `X` is used. The criterion therefore applies to sets of test
functions that carry no module structure of their own, as long as the functionals
concerned are linear on finite combinations of tests.
