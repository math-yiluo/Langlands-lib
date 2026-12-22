# A uniform estimate for chart multiplication

`Langlands.Endoscopy.Tempered.MixedChartStatement` gives a consequence of
`Langlands.Endoscopy.Generic.ChartAddition` for the character expansion
used in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Appendix D.4, pp. 188–189. It supplies the error estimate
for translating a test supported in shrinking chart neighborhoods.

Let \(e\) be an open partial homeomorphism from a normed vector space \(Y\)
over a nontrivially normed field \(F\) to a topological group \(G\).
Suppose \(0\) belongs to its source, \(e(0)=1\), and
\[
 (x,v)\longmapsto e^{-1}(e(x)e(v))-(x+v)
\]
has strict derivative zero at the origin. Then `MixedChart F e` holds.
This property retains the two conditions at zero and asks for the following
uniform estimate, expressed using neighborhoods alone.

Given compact \(L\subset Y\) and a neighborhood \(U\) of zero in \(Y\),
there are neighborhoods \(D\) of \(1\) in \(G\) and \(V\) of \(0\) in \(F\)
such that \(s z\) belongs to the chart source for \(s\in V\setminus\{0\}\)
and \(z\in L\). For these \(s,z\), if either \(h\) or \(h e(s z)\) belongs
to \(D\), both belong to the chart target and for some \(u\in U\),
\[
 e^{-1}(h e(s z))=e^{-1}(h)+s z+s u.
\]
Allowing either endpoint to lie in \(D\) accounts for translations that
enter the support of a test.
