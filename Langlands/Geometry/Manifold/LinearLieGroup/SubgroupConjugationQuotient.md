# The conjugation quotient of a Lie subgroup

For a subgroup \(H\) of a topological group \(G\),
`Langlands.LinearLieGroup.ConjugationQuotient H` is the quotient of
\(G\times H\) by the action \(a\cdot(x,u)=(ax,aua^{-1})\) of \(H\). The
projection is open because the saturation of an open set is a union of
its translates by this action. The quotient has its Borel measurable
space and inherits second countability from \(G\). The map
`ConjugationQuotient.conjugate` is the continuous descent of
\((x,u)\mapsto x^{-1}ux\).

For an exponential Lie subgroup with Lie algebra \(W\subseteq\mathfrak g\),
a projection onto \(W\) splits a parameter into \(X+Y\), with \(Y\in W\)
and \(X\) in the kernel of the projection. The chart at the class of
\((g_0,u_0)\) sends this parameter to the class of
\((\exp(-X)g_0,u_0\exp Y)\). Uniqueness of the slice decomposition for
small \(X\) follows from injectivity of the translation chart and the
existence of short subgroup logarithms. On the open image of the
translation chart, \(xg_0^{-1}=\exp(Y_1)\exp(-X_1)\). A representative is
in the chart image if the normalized element
\(\exp(-Y_1)u\exp(Y_1)\) lies in the subgroup box at \(u_0\). This
condition defines an open set of representatives whose quotient image
is exactly the chart image.

The descended map in these coordinates is the conjugation chart followed
by conjugation by \(g_0^{-1}\). At a point where
\(\det(1-\operatorname{Ad}(u_0^{-1})\mid\mathfrak g/W)\ne 0\), the
Jacobian of the conjugation chart is nonzero at the origin. The inverse
function theorem gives `IsExpLieAlgebra.exists_isOpenEmbedding_conjugate`.

The construction extends the commutative subgroup chart in
`ConjugationPushforward`. It uses that module's uniqueness criterion and
the subgroup exponential coordinates and relative Jacobian in
`SubgroupConjugationJacobian`.
