# The induced operator on twisted relative cohomology

The proof uses `CohomologyPullback.cohomologyMap` to pull cocycles back on the
Lie algebra arguments. The intermediate group and Lie algebra actions are
obtained by composing with \(\theta_K\) and \(D\), respectively. The two
coefficient intertwining identities make \(A\) a `coefficientIntertwiners`
element from those actions to the original actions. The proof then composes
with the map on cohomology supplied by `HarishChandraPair.cohomologyMap`.

`Submodule.mapQ_apply` computes the composite on the class of any cocycle.
The resulting cocycle is precomposed by \(D\) and postcomposed by \(A\), so the
composite satisfies `EquivariantTwistedCohomologyOperatorStatement` on
representatives. Surjectivity of the quotient map then gives uniqueness of
the operator.

The pullback and the coefficient map realize the action on relative
cohomology in Clozel's definition of the twisted Euler–Poincaré number.
[Clozel 1991, §3.2, p. 110](https://www.numdam.org/articles/10.1007/BF02699257/)
