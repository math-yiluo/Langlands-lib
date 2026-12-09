# Characteristic coefficients and power sums

`powerTrace k` extends the trace of the \(k\)-th matrix power to the space
of lower coefficients of monic polynomials. The extension takes the trace
on the action matrix of the polynomial generator from
`RegularCoefficientSlice`. Each entry of that matrix is constant or the
negative of a coefficient. Induction on the power and entrywise matrix
multiplication give real smoothness. The companion characteristic polynomial
and `trace_pow_eq_sum_roots_charpoly_pow` give agreement with the trace on
every complex matrix, including matrices with repeated characteristic roots.

`powerSumCoordinates` keeps the powers \(1,\ldots,n\) in each factor.
`coefficientsFromPowerSums` recovers the coefficients through Newton's
identities. For the reversed characteristic polynomial \(P\), write \(c_b\)
for its coefficient of \(X^b\) and \(s_d\) for the trace of the \(d\)-th
power of the matrix. The identity
\(P\,\mathrm{polynomialTraceSeries}(P)=-X P'\) follows by cancelling the
power series inverse of \(P\), since \(c_0=1\).
`matrixTraceGeneratingSeries` identifies the positive-degree coefficients of
the trace series with \(s_d\) and gives
\((k+1)c_{k+1}=-\sum_{b=0}^{k}c_b s_{k+1-b}\).
The implementation uses this finite recursion starting with \(c_0=1\).
Each step is real smooth and strong induction verifies its characteristic
coefficient value. Reversal recovers the coefficient order \(X^0,\ldots,X^{n-1}\).

Evaluation on the action matrices proves
`coefficientsFromPowerSums_powerSumCoordinates`. Evaluation on arbitrary
matrices also expresses their characteristic-coefficient map as the smooth
composition of `matrixPowerCoordinates` and `coefficientsFromPowerSums`.
