# Rationality of the prime Tate trace in every characteristic

Let \(X/S\) be an abelian scheme of relative dimension \(g\), let \(\ell\) be a prime
invertible on \(S\), and let \(s:\operatorname{Spec}\Omega\to S\) be a geometric point with
\(\Omega\) algebraically closed of any characteristic. For a rational endomorphism
\(f\in\operatorname{End}^0(X)\), the trace of \(f\) on the rational \(\ell\)-adic Tate module
\(V_\ell X_s\) lies in \(\mathbb Q\subset\mathbb Q_\ell\). This is the trace part of
Mumford, *Abelian Varieties*, §19, Theorem 4: the characteristic polynomial of an
endomorphism on \(V_\ell\) has rational coefficients independent of \(\ell\).

## Declarations

- `trace_eq_neg_charpoly_nextCoeff`: on a finite-dimensional vector space the trace of a
  linear map is minus the next-to-leading coefficient of its characteristic polynomial
  (Mathlib's matrix statement transported through a chosen basis).
- `ratLift φ h`: a `ℚ`-linear map `φ : M →ₗ[ℚ] ℚ_[ℓ]` all of whose values lie in the image
  of `ℚ`, regarded as a `ℚ`-linear map `M →ₗ[ℚ] ℚ`; `algebraMap_ratLift` says that
  composing it with `ℚ → ℚ_[ℓ]` gives `φ` back.
- `primeEndomorphismTraceAt_specAlgebraicClosure_mem_range`: for an abelian variety over a
  field `k` and a prime `ℓ` nonzero in `k`, the value of `primeEndomorphismTraceAt` at the
  algebraic closure `Scheme.specAlgebraicClosure k` is rational.
- `primeEndomorphismTraceAt_mem_range`: the statement above at every geometric point
  `Over.mk s` of an abelian scheme over any base, for every prime `ℓ` that is a unit in
  `Γ(S, ⊤)`.

## Proof

Over a field, write the rational endomorphism as a finite sum of elementary tensors
\(q\otimes f\) with \(q\in\mathbb Q\) and \(f\) an integral endomorphism; the trace is additive,
so it suffices to treat one tensor. The Library theorem
`exists_rationalEndomorphismCharacteristicPolynomial` gives a polynomial \(P\in\mathbb Q[x]\)
whose image in \(\mathbb Q_\ell[x]\) is the characteristic polynomial of \(f\) on \(V_\ell\) at
the algebraic closure. Hence the trace of \(q\otimes f\) is \(q\cdot(-\text{nextCoeff}\,P)\),
a rational number.

At a geometric point \(s\) of an arbitrary base, `primeEndomorphismTraceAt_baseChange`
identifies the trace at `Over.mk s` with the trace on the pullback \(X_s\) over
\(\operatorname{Spec}\Omega\) at the identity point, and `primeEndomorphismTraceAt_geometric`
moves it to the point `Scheme.specAlgebraicClosure Ω` of \(\operatorname{Spec}\Omega\); the
field case then applies. The unit condition on \(\ell\) passes from \(S\) to \(\Omega\) along
the global-sections map of \(s\).

No characteristic-zero assumption is made; this is what distinguishes the result from the
characteristic-zero comparison `geometricEndomorphismTraceComparison`.
