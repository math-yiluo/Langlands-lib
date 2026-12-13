# The Weil restriction of the diagonal parameters

`DiagonalParameter.weilIso` identifies the diagonal similitude group scheme over the multiplier ring $R$ with the Weil restriction of $\mathbb G_m$ from `Coeff R E n`. This algebra has a copy of the full product of coefficient rings for each first index of a reversal orbit. It also has one copy of $R$ when reversal has no fixed index, including when $n=0$.

This is a consequence of `DiagonalParameter.testEquiv` and `WeilGm.pointsEquiv`. On a test scheme with global sections $A$, `distribute` commutes tensor factors and distributes tensor product with $A$ over these finite products. Passing to units gives the independent entries and the optional scalar. Tensor induction shows that both types of coordinates commute with maps of test algebras. The corresponding restriction identities for `testEquiv` then give the isomorphism by `GroupScheme.isoOfPointModels`.
