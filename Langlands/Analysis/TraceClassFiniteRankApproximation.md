# Trace class from quantitative finite-rank approximation

`TraceClassFiniteRankApproximationStatement` concerns a bounded Hilbert-space endomorphism \(A\) and a sequence of finite-rank endomorphisms \(R_n\). For nonnegative \(B,C\) and a natural number \(d\), suppose that
\[
\operatorname{rank}(R_n)\le B(n+1)^d,\qquad
\|A-R_n\|\le C(n+1)^{-d-2}.
\]
Then \(A\) is trace class.

The proof `traceClassFiniteRankApproximation` uses the series with terms \(D_0=R_0\) and \(D_{n+1}=R_{n+1}-R_n\). The range of a difference is contained in the sum of the two ranges. Its rank is therefore bounded by \(B(2^d+1)(n+1)^d\), and its norm is bounded by \(2C(n+1)^{-d-2}\). The product is bounded by a constant times \((n+1)^{-2}\). The terms also have summable operator norms. Their partial sums telescope to \(R_n\), which converges in operator norm to \(A\). The finite-rank series criterion then gives trace class.
