# Reaching one separating wall

`Transport.exists_adjacent` is a geometric lemma for the rational apartment
of `FacetIwahoriHecke`. Assume each closed segment between positions meets
only finitely many walls. Given regular positions \(c,p\) separated by at
least one wall, the lemma finds a regular \(y\) separated from \(c\) by
just one of those walls.

`metWalls` includes incidence at either endpoint. The proof first shows
that moving an endpoint \(v\) a sufficiently short positive rational
distance towards another position introduces no new walls on the segment
from \(c\). Only finitely many walls meet the segment in the direction
of movement. For each of them missing \(v\), continuity of its root
coordinate keeps the short segment on the original side.

Among nonempty sets of walls met from \(c\) that are contained in the
original set, choose one of least cardinality. Truncating the segment at
a meeting point \(v\) leaves this set unchanged. Every other wall in the
set passes through \(v\), since truncating earlier would omit the wall
first chosen. If one wall had a point outside another, one could move a
short distance along the first, on the side of the second containing \(c\).
The resulting segment would still meet the first wall and miss the second,
contradicting minimality. Thus all walls in the minimal set coincide.

Extending the segment slightly past \(v\) crosses its unique wall and
introduces no other. The new endpoint is regular and has the required
separating set.
