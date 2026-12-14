# Ordering the normalized rays

`Langlands.RealReductive.orderedRootWalls` proves `OrderedRootWallsStatement`. Normalize each $a_i$ to $b_i=a_i/f(a_i)$. These points are distinct by the positive proportionality hypothesis. Apply `Module.exists_dual_forall_apply_ne_zero` to the differences $b_i-b_j$ for $i\ne j$ to obtain $g$ separating the points.

Order the indices by increasing $r_i=g(a_i)/f(a_i)$. At position $i$ in the resulting enumeration $e$, use the functional $d_i=g-r_{e(i)} f$. The sign of $d_i(a_{e(j)})$ is the sign of $r_{e(j)}-r_{e(i)}$. For each intermediate chamber take the sum of the two neighboring wall functionals. Their signs agree except at the two boundary rays, where one vanishes and the other gives the required strict sign. Use $f$ initially and $-f$ at all positive steps at or beyond the size of the family. This also handles the empty family.
