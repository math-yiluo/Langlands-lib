# Root counts for products of type A components of bounded rank

`SmallTypeAComponentRootBoundStatement` gives at most twenty-two roots for a finite reduced integral root datum with total simple rank at most five, when every Cartan component has type A of rank at most four.

`TypeAComponentRootBoundStatement` treats all type A components of total simple
rank \(t\le 7\). It gives at most \(t(t+1)\) roots in the whole datum.

In a numbered component of rank `n`, the signed interval combinations of
consecutive simple roots are indexed by the `n(n+1)` ordered pairs of distinct
endpoints in `Fin (n + 1)`. Each simple reflection acts on both endpoints by
the corresponding adjacent transposition. Lean checks this identity for
`n ≤ 7`. Reflections at vertices of other components act trivially by the zero
cross-pairings. Induction by simple reflections puts every actual root in the
resulting list, and injectivity of the root map gives the cardinality bound.
Each component of rank \(n\) contributes at most \(n(t+1)\), giving the general
bound. For the smaller bound, if a component has rank four, the other ranks
sum to at most one. When all ranks are at most three, each component contributes
at most four times its rank. These bounds give the maximum of twenty-two.

These bounds supply the root counts for the dimension estimates in Platonov
and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.6, Theorem 6.26,
printed p. 355, and §6.8, Lemma 6.32, printed pp. 380–381.
[Chapter 6](https://www.sciencedirect.com/science/article/pii/S0079816908620711)
