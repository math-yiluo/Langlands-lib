# Factorial-weighted power series

Put \(w_k=1/\sqrt{k!}\). The bound
`pow_div_sqrt_factorial_le` is obtained by taking square roots of
\((x^2)^k/k!\leq \exp(x^2)\) for \(x\geq 0\). For coefficients satisfying
\(\|b_k\|\leq M w_k\), this gives a uniform bound on
\(R^k\|b_k\|\) at each radius \(R\).
`radius_mkPiRing_eq_top_of_norm_le` applies the radius criterion for formal
multilinear series to the multilinear maps represented by the \(b_k\).
In a complex Banach space the resulting series defines an entire function.

`exists_differentiable_lp_one_factorialPowers` constructs the holomorphic map
\(q:\mathbb C\to\ell^1(\mathbb N,\mathbb C)\) with \(q(z)_k=z^kw_k\).
For this map the \(k\)-th power series coefficient is the sequence
supported at \(k\) with value \(w_k\). For any \(p\in\ell^1\),
`summable_factorialWeighted` proves absolute convergence of
\(\sum_k t^kw_k p_k\). The bound on \(|t|^kw_k\) gives
\[
  \left|\sum_k t^k w_kp_k\right|
    \leq \sqrt{\exp(R^2)}\,\|p\|_1 \qquad (|t|\leq R)
\]
in `norm_tsum_factorialWeighted_le`.
`contDiff_factorialWeighted` uses the entire series with coefficients
\(w_kp_k\) and restricts it to the real axis. At \(p=q(z)\), the two factors
of \(w_k\) give \(1/k!\), so
`tsum_factorialWeighted_factorialPowers` identifies the sum with
\(\exp(tz)\). These estimates and identities follow from the exponential
series and Mathlib's power series and \(\ell^1\) constructions.
