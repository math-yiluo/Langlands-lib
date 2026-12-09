# Isolated traces on generalized eigenspaces

The three propositions compare traces of commuting endomorphisms on a finite family
of finite-dimensional vector spaces over an algebraically closed field with traces
on the maximal generalized eigenspaces of one of the endomorphisms. The spaces,
restrictions and traces are Mathlib's
`Module.End.maxGenEigenspace`, `LinearMap.restrict` and `LinearMap.trace`.

- `WeightedIsolatedTraceStatement` assumes the weighted traces of
  `T i ^ m * Ψ i` sum to zero for every positive exponent. For every `μ ≠ 0`,
  the weighted traces of `Ψ i` restricted to the generalized `μ`-eigenspaces
  of `T i` also sum to zero.
- `GradedIsolatedTraceStatement` uses alternating weights `(-1)^i` and a finite
  set `Λ` of nonzero scalars. If the alternating trace sum of the products agrees
  at every positive exponent with `∑ ν ∈ Λ, a ν * ν ^ m`, the alternating
  trace sum of the restrictions to the generalized `μ`-eigenspaces is `a μ` on
  `Λ` and zero off `Λ`, for every `μ ≠ 0`.
- `BoundedGradedIsolatedTraceStatement` takes the same finite set of nonzero
  scalars and makes the same recovery using only `D < m ≤ 2 D + Λ.card`,
  where `D` is the sum of the dimensions of the spaces.

The `OverFieldStatement` variants drop algebraic closure and keep the other
hypotheses and conclusions. These are consequences of Cayley–Hamilton and the
vanishing of the trace of a nilpotent endomorphism.

The product of the characteristic polynomials of the `T i` and the factors
`X - C ν` for `ν ∈ Λ` has degree `D + Λ.card`. To isolate a nonzero root `μ`,
divide by its full factor `(X - C μ)^k` and multiply by `X^(D+1)`. Because
`k ≥ 1`, the resulting polynomial has exponents in `D < m ≤ 2 D + Λ.card`.
