# Removing duplicate asymmetric orbits on both sides

In the change of coordinates for Mœglin–Waldspurger I.6.3(13), the two
enlargements must retain the same representatives. `Selected` takes
the positive coordinates whose orbit passes the test `Retained` from
`DiagramOpposition`.

`Isolated` requires constant positive sign on every discarded row.
`isolate` constructs such a system, keeping the symmetric gauges,
all coroot maps and all signs on the retained rows. This is a choice of
signs before forming the products. No invariance of a product under an
arbitrary change of signs is assumed. With this choice every inversion
belongs to a retained row.

`allBack` transports a positive coordinate by the inverse automorphism
and returns to the positive representative. On the support the gauge
representative stays in the same row. Elsewhere the action and opposition
both preserve the row. The geometric action uses this map directly, and
the dual action uses it through the Weil homomorphism. These identities
and the two inversion tests give `selectGeom` and `selectDual`, so that
`PositiveRestriction` applies in both complexes.
