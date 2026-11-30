# Boundary stalks and inertia on a smooth curve

`boundaryStalkInertia` proves `BoundaryStalkInertiaStatement`. The local
monodromy and boundary stalk comparisons are those of Laumon (1987),
(2.2.1), pp. 155–156.

On a nonempty affine chart, smoothness over the finite field gives
integrally closed stalks and a dimension bound of one. These give the
Dedekind domain structure on the chart ring. The prime of the specified
closed point is nonzero. The zero prime would map to the generic point,
whose field stalk has dimension zero, whereas the closed point has
local dimension one. The residue field of the closed point is finite
over the base field, and the quotient of the chart ring by its prime
has finite underlying set. The function field is the fraction field of
the chart ring and has the characteristic of the base field.

For each prime of the integral closure above the closed-point prime,
`boundaryMonodromy_restriction` identifies the local monodromy with the
restricted generic monodromy. `placeCompletion` applied to the
chart supplies the completion comparison with inertia and the residue
action. `exists_boundaryStalkRestriction_family` supplies the
specialization maps with their invariant images and their compatibility
with conjugation, using the same maps for both assertions.
