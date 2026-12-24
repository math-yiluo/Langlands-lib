# Completion at the marked quotient places

On either quotient chart, let \(A\) be the invariant ring and
\(\mathfrak p\) the ideal of its marked point. The expansion in the marked
parameter extends to a \(k\)-algebra isomorphism
\[
    \widehat A_{\mathfrak p}\;\simeq\; k[[X]]
\]
where the left side denotes the \(\mathfrak p\)-adic completion of \(A\).
The formula `markedCompletion_of` recovers the expansion `markedSeries`
after composition with the completion map.

The proof first treats a homomorphism \(f:A\to B\) with ideals \(I,J\)
and \(B\) complete and separated for \(J\). Suppose that the preimage of
each \(J^m\) is \(I^m\) and that every element of \(B\) is in the image
of \(f\) modulo \(J^m\). These conditions give isomorphisms
\(A/I^m\simeq B/J^m\). Checking on representatives proves compatibility
with reduction. Composing with the projections of the completion of \(A\)
and taking the limit gives a map to \(B\). The finite isomorphisms detect
equality, so this map is injective. Their inverses give compatible
representatives in the completion of \(A\) for each element of \(B\),
proving surjectivity. Checking all finite reductions proves the formula
on \(A\).

Apply this argument to \(f=\mathrm{markedSeries}\) and \(J=(X)\), using
`markedSeries_dvd_iff` and `markedSeries_approx` from `DiagonalMarkedSeries`.
The formula on \(A\) shows that the isomorphism preserves \(k\)-scalars.
