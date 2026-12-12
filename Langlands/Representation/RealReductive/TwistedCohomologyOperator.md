# The operator on twisted relative cohomology

Pullback on relative cohomology first changes the actions to their pullbacks
along the inverse twist maps on the Lie algebra and the compact group. The
coefficient intertwiner then gives the map back to cohomology with the original
coefficient actions. The proof uses `CohomologyPullback.cohomologyMap` and
`HarishChandraPair.cohomologyMap`. On a cocycle the composition precomposes by
the inverse Lie map and postcomposes by the coefficient intertwiner.

Every class has a cocycle representative. The composite therefore satisfies
`IsTwistedCohomologyOperator`, and the same formula on representatives
identifies every other operator satisfying this predicate. Applying uniqueness
in each degree gives uniqueness of `HasTwistedEulerPoincare`.

This is the relative cohomology construction used in Clozel's definition of
the twisted Euler–Poincaré number. [Clozel 1991, §3.2, p. 110](https://www.numdam.org/articles/10.1007/BF02699257/)
