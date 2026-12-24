# Laurent expansions of the diagonal function fields

Let \(E/F\) be the compatible fraction fields of a chart of the diagonal
cover and its quotient. At a branch \(o\) of the cover, `FibrePoint.laurent`
embeds \(E\) in \(K((t))\). At the marked point of the quotient,
`markedLaurent` embeds \(F\) in \(k((t))\). With the marked branch upstairs,
these embeddings commute with \(F\to E\) and the coefficient inclusion
\(k((t))\to K((t))\) (`map_markedLaurent`).

The construction extends the expansions of `DiagonalBranch` and
`DiagonalMarkedSeries` to fractions using their injectivity. In the same
way `laurentMap` extends a change of coefficients on power series.
For \(x\in F\), write \(x=a/b\) with \(a,b\) in the invariant ring.
Compatibility follows from `map_markedSeries` separately on \(a\) and \(b\).

Write \(\iota\) for the marked embedding of \(E\), \(\phi\) for the
arithmetic Frobenius of \(K/k\) acting on coefficients and \(\xi\) for
the multiplier at the chosen marked fibre. Then `arithmetic_laurent` gives
\[
  \phi(\iota(x))=\iota(\operatorname{deckEquiv}(\xi)(x)) \qquad (x\in E).
\]
For regular functions this is `frobenius_atOrder` on every coefficient.
For a fraction, apply the regular formula to its numerator and denominator
and use the action on the chart from `DiagonalFunctionField`.
