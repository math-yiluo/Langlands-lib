# Holomorphic functions of several complex variables are analytic

Module `Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement`, namespace
`Langlands.Analysis.SeveralComplex`. The module states the proposition
`HolomorphicAnalyticStatement` and does not prove it.

## Statement

Let `d` be a natural number, `U` an open subset of `Fin d → ℂ` and
`f : (Fin d → ℂ) → ℂ` a function that is complex (Fréchet) differentiable at
every point of `U` (`DifferentiableOn ℂ f U`; since `U` is open, this is
differentiability at each point of `U`). Then `f` is analytic at every point of
`U` (`AnalyticOnNhd ℂ f U`): for each `a ∈ U` there are a formal power series
`p` (a family of continuous symmetric multilinear maps `pₙ` on `ℂ^d`) and a
radius `r > 0` with `f (a + h) = ∑ₙ pₙ (h, …, h)` for `‖h‖ < r`.

For functions `ℂ → E` of one complex variable, the corresponding result is
Mathlib's `DifferentiableOn.analyticAt` (in `Mathlib.Analysis.Complex.CauchyIntegral`).

## Relation to the source

J. Lebl, *Tasty Bits of Several Complex Variables*, version 4.4 (2026); literature
ID `lebl-tasty-bits-several-complex-variables-v4.4`, SHA-256
`729cdb8a00685da581c0a67408b06fa2a375e02317e4937d363c70ca43718f77`. PDF page
numbers equal printed page numbers.

- Definition 1.1.2 (p. 14): for `U ⊂ ℂⁿ` open, `f : U → ℂ` is *holomorphic* if it
  is locally bounded and complex differentiable in each variable separately.
- Theorem 1.2.1 (p. 20): let `Δ = Δ_ρ(a) ⊂ ℂⁿ` be a polydisc and `f : Δ̄ → ℂ` a
  continuous function holomorphic in `Δ`. Then on `Δ`, `f` equals a power
  series `∑_α c_α (z − a)^α`, summed over multi-indices `α`, converging
  uniformly absolutely on compact subsets of `Δ`. The proof (pp. 20–21)
  expands the Cauchy kernel in the Cauchy integral formula on the
  distinguished boundary of `Δ` (Theorem 1.1.4, p. 16) as a geometric series.

A function that is complex Fréchet differentiable on `U` is continuous, hence
locally bounded, and complex differentiable in each variable separately, so
it is holomorphic in the sense of Definition 1.1.2. Around `a ∈ U` choose a
polydisc `Δ` whose closure lies in `U`; Theorem 1.2.1 applies to `f` restricted
to the closure. Grouping the absolutely convergent series by total degree `n`
gives the homogeneous polynomials `h ↦ ∑_{|α| = n} c_α h^α`, the diagonals of
the multilinear maps `pₙ`. Their sum converges for `h` in a ball inside `Δ - a`,
which is analyticity at `a` in Mathlib's sense.
