# Existence of integral models at the origin

`Facet.originModelExistence` proves `OriginModelExistenceStatement` by applying
`originModelExistence_of_lifts` from `FacetOriginLifts` to two results.

* `originLiftExistence` supplies simultaneous lifts for the given chart and
  every split chart normalized by the same words, under the good characteristic
  and rank bounds. The lifts include a model with reductive descent and
  compatible identifications on residue points and tangent vectors.
* `separableLatticeStabilizer` characterizes the integral points of such a
  model over the integers of the separable closure. All rational characters
  must have integral values, and the adjoint action must preserve membership
  in the Lie lattice in both directions.

The reduction constructs `Chart.OriginLifts.originModel`. The simultaneous
lifts of toral directions and root vectors identify its Lie lattice with
the integral coordinate bound at the origin. In particular, their reductions
span the special tangent space, so Nakayama's lemma gives the bound on the
whole integral Lie module. This lattice identification turns the intrinsic
integral-point criterion into the chart criterion. The torus lifts give the
required character reductions, and equivariance of the tangent comparison
gives compatibility with the adjoint action.
