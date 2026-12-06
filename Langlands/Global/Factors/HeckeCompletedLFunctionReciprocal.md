# The reciprocal of a completed Hecke L-function near the edge of absolute convergence

Let \(\chi\) be a Hecke character of a number field \(K\), and let \(\Lambda\)
satisfy `HeckeCharacter.IsCompletedLFunction χ Λ`. That is, \(\Lambda\) is
meromorphic on \(\mathbb C\), and on some right half-plane the Euler product of
the finite local factors converges to \(\Lambda(s)\,D(s)\). Here \(D\) is the
product of the denominators of the archimedean local factors, an entire
function. Suppose \(\|\chi_v(\varpi_v)\| = N(v)^{-\beta}\) at every finite place
\(v\); `HeckeEulerProduct.exists_norm_finiteComponent_uniformizer` shows that
every Hecke character has such an exponent \(\beta\). This module shows that
\(1/\Lambda\) agrees with a holomorphic function on the half-plane
\(1 < \beta + \operatorname{Re} s\). When \(\chi\) is the idele norm itself, it
shows the same near \(s = 0\), which lies on the boundary of that half-plane.

All statements about \(1/\Lambda\) have the form

```
∃ c : ℂ → ℂ, AnalyticAt ℂ c s₀ ∧ ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ Λ s → c s = (Λ s)⁻¹
```

The values of \(\Lambda\) at its poles are arbitrary: `IsCompletedLFunction`
constrains \(\Lambda\) only as a meromorphic function. So the comparison is made
only at points where \(\Lambda\) is holomorphic.

## The reciprocal Euler product

`HeckeEulerProduct.inverseEulerProduct χ s` is
\[
  Q(s) = \prod_{v<\infty} \bigl(1 - a_v(s)\bigr),
\]
where \(a_v(s)\) is `HeckeEulerProduct.coeff χ v s`. This is
\(\chi_v(\varpi_v)N(v)^{-s}\) when \(\chi_v\) is unramified and \(0\) otherwise.
The finite local factor at \(v\) is \((1-a_v(s))^{-1}\)
(`HeckeEulerProduct.lFactor_eq`).

- `HeckeEulerProduct.differentiable_coeff`: each \(a_v\) is entire.
- `HeckeEulerProduct.summable_norm_coeff`,
  `HeckeEulerProduct.hasProd_one_sub_coeff`,
  `HeckeEulerProduct.inverseEulerProduct_ne_zero`,
  `HeckeEulerProduct.hasProd_lFactor`: for \(1 < \beta + \operatorname{Re} s\),
  \(\sum_v |a_v(s)|\) converges, the product defining \(Q(s)\) converges to a
  nonzero value, and the Euler product of the local factors converges to
  \(Q(s)^{-1}\). This uses `HeckeEulerProduct.norm_coeff_le` and
  `HeckeEulerProduct.summable_absNorm_rpow`.
- `HeckeEulerProduct.differentiableOn_inverseEulerProduct`: \(Q\) is
  holomorphic on \(1 < \beta + \operatorname{Re} s\). On each smaller
  half-plane \(\sigma_1 < \operatorname{Re} s\) with \(1 < \beta + \sigma_1\),
  \(|a_v(s)| \le N(v)^{-(\beta+\sigma_1)}\) is a summable bound. So the product
  converges locally uniformly (Mathlib's
  `Summable.hasProdLocallyUniformlyOn_one_add`), and its limit is holomorphic
  (`TendstoLocallyUniformlyOn.differentiableOn`).
- `HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles`: if
  \(|\chi(x)| = \|x\|^k\) for every idele \(x\), then the exponent is
  \(\beta = k\). Evaluate at the idele that is \(\varpi_v\) at \(v\) and \(1\)
  elsewhere; its norm is \(N(v)^{-1}\).

## The completed L-function

- `HeckeCharacter.IsCompletedLFunction.exists_mul_mul_eq_one`: there is an entire
  \(D\) with \(\Lambda(s)\,D(s)\,Q(s) = 1\) at every \(s\) with
  \(1 < \beta + \operatorname{Re} s\) where \(\Lambda\) is holomorphic. Here
  \(D\) is the product of the archimedean denominators supplied by
  `IsCompletedLFunction`. Far to the right, the identity holds by uniqueness of
  the limit of the Euler product. The function \(\Lambda D Q - 1\) is
  meromorphic on the half-plane, which is connected, and it vanishes on an open
  subset. So its order is infinite at every point of the half-plane (Mathlib's
  `MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`). At a point
  where \(\Lambda\) is holomorphic, continuity gives the value \(0\).
- `HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq`: for
  \(1 < \beta + \operatorname{Re} s_0\), \(1/\Lambda\) agrees near \(s_0\) with
  the holomorphic function \(D\,Q\), wherever \(\Lambda\) is holomorphic.
- `HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq_of_eq_norm`: if
  \(\chi(x) = \|x\|\) for every idele \(x\), then \(1/\Lambda\) agrees near
  \(0\) with a function holomorphic at \(0\), wherever \(\Lambda\) is
  holomorphic. Here \(\beta = 1\), and the point \(0\) is on the boundary of
  the half-plane.
  For real \(t > 0\), every factor \(1 - a_v(t)\) is a real number in
  \([0, 1]\), so \(|Q(t)| \le 1\), and \(|\Lambda(t) D(t)| \ge 1\) at every
  \(t > 0\) at which \(\Lambda\) is holomorphic. (The definition of a
  completed L-function constrains \(\Lambda\) only where it is holomorphic, so
  the bound is not claimed elsewhere; near \(0\) the points \(t > 0\) at
  which \(\Lambda\) is holomorphic are all but finitely many, since
  \(\Lambda\) is meromorphic.) Suppose the
  order of \(\Lambda\) at \(0\) were positive. Then \(\Lambda(s) D(s) \to 0\)
  as \(s \to 0\), which is impossible along such \(t \to 0^+\). Hence the order of
  \(\Lambda\) at \(0\) is at most \(0\), and that of \(1/\Lambda\) at least
  \(0\). Mathlib's `MeromorphicAt.meromorphicOrderAt_nonneg_iff` then gives a
  holomorphic \(g\) with \(1/\Lambda = g\) on a punctured neighbourhood of
  \(0\). If \(\Lambda\) is holomorphic at \(0\), its order there is \(0\), so
  \(\Lambda(0) \ne 0\), and continuity gives \(g(0) = 1/\Lambda(0)\).

In Tate's normalization the completed L-function of the idele norm is
\(s \mapsto \xi_K(s+1)\), with a pole at \(s=0\). The last result says only that
\(\Lambda\) does not vanish at \(0\). It does not locate the pole or compute
its residue.
