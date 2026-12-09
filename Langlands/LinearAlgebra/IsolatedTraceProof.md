# Polynomial isolation of traces

The proof works over an arbitrary field. Fix a nonzero scalar `μ` and form
\[
  Q(X)=\prod_i \operatorname{charpoly}(T_i)\prod_{\nu\in\Lambda}(X-\nu).
\]
The polynomial is monic of degree `D + Λ.card`. Factor out the full power
`(X - μ)^k`, leaving a polynomial `q` with `q(μ) ≠ 0`, and set
`p = X^(D+1) * q`. Then `p(μ) ≠ 0`. Cayley–Hamilton makes `Q(T i)` zero,
so `(T i - μ • 1)^k * p(T i) = 0` and `p(T i)` has image in
`E i = (T i).maxGenEigenspace μ`. Evaluating `(X - μ)^k * p` at any
`ν ∈ Λ` gives zero, so `p(ν) = 0` whenever `ν ≠ μ`.

`trace_aeval_mul_of_range_le_maxGenEigenspace` factors `p(T i) * Ψ i` through
`E i` and uses `LinearMap.trace_comp_comm'` to compute the trace there.
Restriction commutes with polynomial evaluation, as one sees term by term
on powers. On `E i`, the restriction of `T i` minus `μ` times the identity
is nilpotent. Since `p - C (p.eval μ)` is divisible by `X - C μ`, the restriction
of `p(T i)` minus `p(μ)` times the identity is also nilpotent. The factors
commute because they are polynomials in the same restriction. The restricted
`Ψ i` commutes with `p(T i)` by `Commute T Ψ`. Mathlib's
`LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent` then identifies the trace
of the product with `p(μ)` times the trace of the restricted `Ψ i`.

If `k > 0`, every exponent of `p` lies in `D < m ≤ 2 D + Λ.card`. The lower
bound follows from the factor `X^(D+1)`, and the upper bound uses
`q.natDegree + k = D + Λ.card`. The hypothesis gives equality on those powers.
`polynomialMomentsEq` extends this equality by linearity to `p`. If `k = 0`,
then `p(T i)` and `p(ν)` for `ν ∈ Λ` are all zero by the same annihilation
identities, which gives the equality on `p` directly. The trace calculation
and the vanishing at all other scalars in `Λ` give the desired coefficient
after cancelling `p(μ)`.

`boundedGradedIsolatedTraceOverField` applies the argument with alternating
weights. `gradedIsolatedTraceOverField` uses the hypotheses for all positive
powers on the specified interval. `weightedIsolatedTraceOverField` takes
`Λ` empty and applies the argument with the supplied weights. The corresponding
algebraically closed forms in [IsolatedTrace](IsolatedTrace.md) are immediate
applications of these three theorems.
