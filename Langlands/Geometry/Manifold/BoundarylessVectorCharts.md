# Vector space charts for a boundaryless Lie group

`boundarylessVectorCharts I G` uses the preferred extended charts as an
atlas modeled directly on the real normed vector space of $I$. Since $I$
is boundaryless, each extended chart has open target. Its transition maps
are smooth by the extended coordinate change theorem.

The coordinate functions and their inverses agree with the original
extended charts. Both model ranges are the entire vector space. The
coordinate criterion for smoothness consequently transfers complex-valued
smooth functions, group multiplication and inversion to the new charts.

The derivative of conjugation at the identity agrees in both models by the
formula for the manifold derivative in extended charts. For the bracket,
`modelLieBracket` records the tangent bracket as a function on the vector
space. The formula in `GroupAdjointDifferential` expresses it as the
antisymmetrized derivative of the left partial derivative of multiplication
in the identity chart. Both models give the same coordinate formula, hence
the same bracket.
