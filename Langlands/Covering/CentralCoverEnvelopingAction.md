# Archimedean differentiation of smooth covering functions

The archimedean Lie algebra of a finite central covering acts through the local projection to the infinite adelic group. Here the archimedean smoothness and finite-level conditions are those of `IsSmoothFunction` in `CentralCoverAutomorphicForms`.

`coverEnvelopingValue` applies the archimedean enveloping action to a smooth slice and evaluates at the identity. Slice locality makes that value independent of the chosen slice. For a point in the full neighborhood of a slice, left translation of the slice by the point's infinite coordinate gives a slice at the new point. The archimedean action commutes with this translation. The resulting formula gives continuity and a smooth slice for the derivative.

Conjugation by an element of the finite level leaves the infinite projection unchanged. Together with right invariance of the original function, this gives the same right invariance for the derivative. Left covariance by a scalar follows by scaling the slice, and multiplication of operators acts by composition. The center-finiteness lemma uses this composition law and commutation with central operators to preserve the same annihilating ideal.
