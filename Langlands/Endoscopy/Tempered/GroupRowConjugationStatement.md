# Changing the endoscopic representative in an ordinary group row

`Langlands.Endoscopy.Tempered.GroupRowConjugationStatement` allows the use of a small conjugate of a logarithm in the exponential comparison for AGIKMS, Appendix D.4, pp. 188–189. It concerns the [weighted source row](OrdinarySourceChartStatement.md) and [projected stable rows](OrderedStableFibersStatement.md).

Work over a characteristic-zero nonarchimedean local field with algebraic closure, in a root-compatible ordinary context for connected reductive groups \(G,S,H\). Assume ordinary Lie geometry for \(D\), the kernel condition on \(P\), the ordinary comparison with \(Q\) for a common additive character, and the [absolute factor conditions](OrdinaryFactorNeighborhoodStatement.md) for \(\Delta\).

Take \(h=\exp(y)\) on the [quasi-split row locus](QuasiSplitRowsStatement.md) and a weighted source row at \(h\) with label \(c\). For every \(t\in H(F)\) the point \(\operatorname{Ad}(t^{-1})y\) lies in the row set of \(D\), and the same group data give a weighted source row at \(t^{-1}ht\) with label \(c\). For every group morphism \(p:H\to L\) as in the statement, a stable row at \(p(h)\) with this label remains a stable row at \(p(t^{-1}ht)\). All representatives, measures and weights remain fixed. The source row may be empty.
