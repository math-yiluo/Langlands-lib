# Small logarithms for ordered transfer rows

`Langlands.Endoscopy.Tempered.OrderedCutoffStatement` is a support estimate for the exponential comparison in the local character expansion argument of AGIKMS, Appendix D.4, pp. 188–189. It treats tests on a product of two groups in their given order.

For three ordinary transfer data \(T,U,V\) with the same labels, `ChartRows.NearRows T U V P` means there are neighborhoods of the identities in the source and in the product of the two targets such that \(P(c)\) holds in either of two cases.

* A conjugate of some source representative at \(c\) meets the source neighborhood.
* Some pair of independently conjugated target representatives at \(c\) meets the product neighborhood.

`ChartRows.OrderedRow` requires \(h\in H(F)\) on the [quasi-split row locus](QuasiSplitRowsStatement.md), the [matching source group row](OrdinarySourceChartStatement.md) at \(h\) with factor \(\Delta\), and the [two stable group rows](OrderedStableFibersStatement.md) at \(p(h),q(h)\). All three transversals have separated rational classes and compact-normalized centralizer measures.

Work over a characteristic-zero nonarchimedean local field with algebraic closure, in a connected reductive ordinary context \(G,S,H\). Suppose \(p,q\) exhibit \(H\) as a product of affine locally finite type group schemes \(L,R\) on points over every scheme over the field. Assume ordinary Lie geometry, finite transversals, admissible cutoffs and square homogeneity. For each neighborhood \(W\) of zero in the Lie algebra of \(H\), `NearRows` holds for the condition that every ordered row at the label, for any \(\Delta\) and \(h\), has [a logarithm conjugate into \(W\)](MatchingCutoffStatement.md). A target hit suffices even when there is no matching source point.
