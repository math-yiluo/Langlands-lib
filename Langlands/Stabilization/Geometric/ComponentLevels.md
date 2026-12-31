# Integral subgroups for one global component

Fix a number field, one [global component](Frame.md) and a
[localization](LocalProduct.md) to a component at each place. These are
internal constructions from affine group points, integral models and the
chosen localization maps. They apply before imposing any condition on
the component indices of a K-family.

## The adelic image

`Component.coefficientLevel` uses the fixed closed representation of
`FiniteTypeIntegralFamily`. At a finite place it takes the subgroup of
points integral in that representation, including integrality of the inverse.
`ComponentLocalization.fromPlaceEquiv` identifies the original coefficient
points with the local group's points by the inverse of the base-change
comparison followed by the given isomorphism. Its application to an adelic
coordinate is the specified localization on adelic points. `level` is the
image of `coefficientLevel` under this equivalence.

`restricted_level` proves that a tuple of local points has an adelic preimage
if and only if almost all its finite entries lie in `level`. In one direction,
project the finite part of the adele and apply
`FiniteTypeIntegralFamily.eventually_projection_mem`. In the other, invert
`fromPlaceEquiv` at every place. Each regular function takes integral values on
this family almost everywhere by `eventually_uniform_integral`. The
exceptional set may depend on the function. `AdelicGroupPoints.glue` then
produces an adelic point with exactly the specified coordinates.

## Changing arithmetic models

For any fixed integral model over a ring of S-integers,
`eventually_level_eq_map` computes `level` as the image of the integral
points of `IntegralModelCompletions.canonicalModel` under the local
isomorphism, outside a finite set. The comparison uses
`IntegralModelCompletions.eventually_subgroup_eq` and
`canonicalSubgroup_eq_subgroup`. The coefficient comparison cancels its
inverse in `fromPlaceEquiv`. The exceptional set works for every choice of
local component and localization at the given place.

Finally, `eventually_reductive_level` applies `genericReductivitySpreading`
and `IntegralModel.ArithmeticSpreading.reductiveModelData`. The resulting
model remains reductive after base change to the canonical local valuation
integers. Retargeting the generic identification along the localization
leaves the integral group unchanged and gives exactly the prescribed
subgroup by `eventually_level_eq_map`.
