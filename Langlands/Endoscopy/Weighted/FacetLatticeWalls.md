# The lattice index as a product of wall parameters

`Iwahori.lattice_wall_product` assumes `WallProductStatement`. The
argument computes the index of the intersection in the initial lattice
for any two regular positions in the chart.

For a segment from \(v\) to \(q\), count the walls meeting it except
those containing \(q\). For a wall defined by the level \(c\) of a
root, the criterion is \(v(\alpha)\le c<q(\alpha)\) or
\(q(\alpha)<c\le v(\alpha)\). At an intermediate point the corresponding
sets on the two subsegments form a disjoint partition. The sets are
finite by `Chart.Realizes.finite_walls_segment`.

Retain a regular position \(p\) behind \(v\) throughout the subdivision.
No wall containing \(v\) can also contain \(q\), since then it would
contain \(p\). On a single `NoCrossing` step every counted wall contains
\(v\). Indeed, the negative of its root level belongs to the coordinate
grid by occurrence, so a strict crossing would reverse a comparison with
the toral part. The product on this step now follows from
`WallProductStatement` and `Chart.Coordinates.lattice_relIndex_of_noCrossing`.
The composition step uses `Chart.Realizes.lattice_relIndex_segment` and
the disjoint partition. Multiple walls at one point are counted together.

At a regular starting position a short extension backwards within the
same alcove supplies \(p\). Regularity of both endpoints identifies the
counted walls with the separating walls.
