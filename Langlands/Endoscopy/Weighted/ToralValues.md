# Constancy of weighted unit sums in a toral neighbourhood

`LocalLieFamily.TermMatch` specifies a bijection between rational classes
at two parameters of the same family, matching the classes by simultaneous
diagonalization and preserving the individual unit integrals. Reindexing
the finite sum gives `TermMatch.value_eq` for weights that agree on matched
classes.

Fix a regular toral representative \(X\) at a lower parameter \(b\) and a
depth \(N\) satisfying `NearbyDepth`, as supplied by `exists_nearbyDepth`.
Consider an unramified stage with a compatible unramified quotient and
a scalar realization of the family at the parameter represented by
\(X_0\), the image of \(X\). Let \(Y\) represent another parameter at this
stage, with `ToralMatch` at depth \(n\ge N\). Assume the lower valuation
vanishes on every positive divisor of the ambient Weyl group order.

* `NearbyDepth.termMatch` uses `exists_classEquiv` and `unitTerm_eq` at
  this depth. It yields `NearbyDepth.trivial_eq` by taking constant weights.
* `NearbyDepth.value_eq` treats weights evaluated by the same function on
  the cocharacter lattice in all ordinary charts at \(X_0\) and \(Y\).
  Diagonalize the lower distinguished representative at \(X\) and take its
  toral chart. `ToralMatch.rootComparison` now supplies compatible square
  roots and the common action, so `ClassMatch.weight_eq` applies to every
  paired class.
* `RootInduction.nearby_character_eq` applies this comparison after projection
  from the endoscopic parameters. Projection preserves the representatives
  and `IsCharacter` gives the common function `inverseValue`.

The bound \(N\) depends on the lower data. Both parameters in each equality
belong to the same upper stage, which may vary after the choice of \(N\).
