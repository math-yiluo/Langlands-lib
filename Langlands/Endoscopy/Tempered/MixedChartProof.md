# Comparing a chart product with the zero increment

`Langlands.Endoscopy.Tempered.mixedChart` proves `MixedChartStatement`.
The two conditions at zero, \(0\in\) source and \(e(0)=1\), are part of
`Generic.ChartAddition`. The estimate is proved in two steps.

**Estimate near \((1,0)\).** Write
\(f(x,v)=e^{-1}(e(x)e(v))-(x+v)\). Since \(f\) has strict derivative zero
at the origin, for each \(c>0\) we have
\(\|f(p)-f(q)\|\le c\|p-q\|\) for all \(p,q\) near the origin of
\(Y\times Y\). For \(h\) in the chart target, put \(x=e^{-1}(h)\) and apply
this to \(p=(x,v)\) and \(q=(x,0)\). The second error vanishes because
\(e(x)=h\) and \(e(0)=1\). The distance between the two arguments is \(\|v\|\)
in the sup norm. Continuity of \(e\), \(e^{-1}\) and the group operations
then gives, for \((h,v)\) near \((1,0)\) in \(G\times Y\), that
\(v\) is in the chart source, that \(h\) and \(h e(v)\) are in the chart
target, and that
\[
 \|e^{-1}(h e(v))-(e^{-1}(h)+v)\|\le c\|v\|.
\]
Pulling this neighborhood back along the continuous map
\((h',v)\mapsto(h'e(v)^{-1},v)\), which sends \((1,0)\) to \((1,0)\), and
intersecting the two neighborhoods gives a product neighborhood
\(D\times B\) of \((1,0)\). For \(v\in B\), the conclusion holds whenever
\(h\in D\) or \(h e(v)\in D\).

**Shrinking the compact set.** Given \(L\) and \(U\), choose an open ball
of radius \(r>0\) about zero inside \(U\), a positive strict upper bound
\(C\) for \(\|z\|\) on \(L\), and apply the first step with \(c=r/C\).
`MixedChart.shrink` uses the generalized tube lemma to show that
\(V=\{s\in F : s z\in B \text{ for all } z\in L\}\) is a neighborhood of
zero. For a unit \(s\in V\) and \(z\in L\), take \(v=s z\) and let \(u\) be
\(s^{-1}\) times the error \(e^{-1}(h e(s z))-(e^{-1}(h)+s z)\). Then
\(e^{-1}(h e(s z))=e^{-1}(h)+s z+s u\), and
\(\|u\|\le c\|z\|<cC=r\), so \(u\in U\).
