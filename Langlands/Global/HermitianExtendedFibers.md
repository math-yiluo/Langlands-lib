# Continuous finite orbital densities for extended Hermitian spaces

`finitePlaneLevelTuple` takes the trace coordinates of the value of the
extended Hermitian form at the finite adeles. For symmetric coefficients
the value is fixed by the involution, so `traceLevelLift_of_symmetric`
recovers it from this tuple. In particular, an equation with the trace
tuple of a rational level is equivalent to the original level equation.

`IsNormalizedPlaneFamily` records compatible measures in the real chart,
on the full adelic space, and on the level space. It also requires a
continuous disintegration of finite additive Haar measure along the finite
level map, with fibers finite on compact sets. Its given family of measures
is obtained by evaluating those fibers at the rational trace tuples.
The lemmas `ae_level` and `finite_on_compacts` give the level condition
almost everywhere and local finiteness for every rational fiber.

`exists_finitePlaneDensity` adapts the separated neighborhood argument of
`HermitianFiniteDisintegration`. The diagonal block is nonempty with
symmetric unit coefficients, and the simple finite dimensional rational
algebra is a division algebra with involution of the second kind. For any
compact open finite test set, choose a normalized real bump supported over a
small neighborhood of the zero vector's level. This neighborhood is chosen
with `exists_separatedRowCutoff` for the compact set of finite levels.
The product of the bump and finite indicator is a Wigner test, so absolute
phase summability gives a continuous level density on the adelic quotient.
The separated neighborhood allows `finite_density` to recover the finite
test density. The theorem `exists_fiber_density_of_compact_open` constructs
the family from these densities.

Given additive Haar measures on the diagonal and skew spaces,
`exists_normalizedPlaneFamily` first applies the real change of variables
`exists_measurePreserving_realPlaneLevelChart`. It chooses the two finite
Haar measures by `exists_addHaar_prod_right` to match `planeHaar` and the
level row measure respectively, then applies the finite density result.
