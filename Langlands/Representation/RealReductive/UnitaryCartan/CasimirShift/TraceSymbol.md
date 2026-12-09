# The trace Casimir symbol in power-sum coordinates

The trace Casimir sends the \(k\)-th power trace in a factor to
\(k\sum_{b=0}^{k-1} P_{k-b}P_b\), where \(P_b\) denotes the trace of the
\(b\)-th power. `tracePowerDrift` extends this formula smoothly to
characteristic-coefficient space by using the companion matrices from
`TraceCoordinates`.

The weighted sum of products of two invariant power-trace derivatives in
one factor is \(kl P_{k+l}\). Across two different factors it is zero.
This follows from `leftInvariantDeriv_tracePower` and the contraction of the
two resulting matrix trace linear forms by `sum_traceDirection_mul`.

For the mixed product on the real group, conjugate the second derivative.
`conj_traceDirection` converts it into the negative trace direction at the
inverse. In the same factor the resulting trace is
\(-kl\operatorname{tr}(g^k(g^{-1})^l)\). Cancelling powers in the group and
applying the factor evaluation homomorphism gives the trace of \(g^{k-l}\)
if \(l\le k\), or the trace of \((g^{-1})^{l-k}\) otherwise.
`tracePower_inverse` identifies the latter with the conjugated trace of
\(g^{l-k}\). Together with the zero mixed product across distinct factors,
these identities give the smooth coefficient-space formulas
`tracePowerSymbol` and `tracePowerConjugateSymbol`.
