# Restriction and reduction of Néron points over the inertia fixed field

The geometric residue map factors through the residue field of the integers
of the inertia fixed field. This residue field is algebraically closed, and
the residue map identifies it with the chosen algebraic closure of the
original residue field. The induced isomorphism of spectra carries the
geometric closed point of the strict trait to the point defined by reduction
in the separable closure.

The pullback adjunction identifies sections of the strict Néron model with
points of the original model over the integers of the inertia fixed field.
On the generic side, `inertiaFixedFieldRestrictionOfPoints_apply` compares
restriction of these points with generic restriction of strict-model
sections. The proof composes the pullback projections with the generic
identification of the Néron model. On the special side,
`inertiaFixedFieldReductionOfPoints_apply` identifies reduction of a
strict-model section with evaluation at the geometric residue point, using
the first projection of the two pullbacks defining the special fibre.
