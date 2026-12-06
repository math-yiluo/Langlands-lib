# Trace isolation from pseudo-coefficients on the tempered spectrum

The module `Langlands.Shimura.PEL.HarrisPseudoCoefficientTraceIsolation`
derives `HarrisDiscreteSeriesTraceIsolationStatement` of
`Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction` from
`HarrisDiscreteSeriesPseudoCoefficientStatement` of
`Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs`.

## Statement

`HarrisTraceIsolationFromPseudoCoefficientStatement D C` is the implication
\[
\texttt{HarrisDiscreteSeriesPseudoCoefficientStatement}\ D\ C
\ \to\ \texttt{HarrisDiscreteSeriesTraceIsolationStatement}\ D\ C .
\]
The four universe levels `u v w h` are free and the same on both sides. The
premise gives, for a character \(\chi\) of the centre of the Harris real
similitude group \(G\), a Haar measure \(\mu\) on the norm-one group and an
essentially discrete-series representation \(P_0\) with central character
\(\chi^{-1}\), a left \(K_\infty\)-finite test function covariant by \(\chi\)
whose trace is \(1\) on \(P_0\) and \(0\) on every inequivalent tempered
representation with central character \(\chi^{-1}\). The Markdown page of
`HarrisPseudoCoefficientInputs` describes it as a derived form of the
pseudo-coefficients of Clozel–Delorme 1985, Proposition 1.1 (printed p. 385),
and 1990, §5.2, Corollaire (printed p. 213). The conclusion asks, for every trace \(c\) on \(P_0\) of
some left \(K_\infty\)-finite test function, for a left \(K_\infty\)-finite
test function with trace \(c\) on \(P_0\) and trace \(0\) on every
inequivalent tempered representation with that central character.

## Proof

`harrisTraceIsolationFromPseudoCoefficient` proves the statement. Given the
data and the trace \(c\), the premise gives a pseudo-coefficient \(f\) of
\(P_0\). The test function is the one-term linear combination \(c\,f\),
left \(K_\infty\)-finite by `isLeftCompactFinite_linearCombination_unit`.
The representation \(P_0\) is tempered by
`RealRepresentation.isTempered_of_isDiscreteSeries` and equivalent to itself
by `RealRepresentation.IsEquivalent.refl`, so \(f\) has trace \(1\) on it.
On an inequivalent tempered representation with central character
\(\chi^{-1}\) the trace of \(f\) is \(0\).
`RealRepresentation.hasTrace_linearCombination` multiplies both traces by
\(c\), keeping the trace-class witness. The test function \(f\) given in the
conclusion's hypotheses is not used.

`harrisDiscreteSeriesPseudoCoefficientReduction` proves the converse
implication under `HarrisCharacterNonvanishingStatement`. Under that
hypothesis the two statements are therefore equivalent. Neither module proves
either statement unconditionally.
