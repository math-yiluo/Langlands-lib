# A product formula for left quotient measure

Let $G$ be a locally compact second countable Hausdorff group, $Z$ and $B$ closed subgroups, and $K$ a compact subgroup with $G=BK$. Suppose a homeomorphism $X\times Z\to B$ sends $(x,z)$ to $a(x)z$, with $a$ continuous. Assume that it carries the product of an s-finite measure on $X$ and a right invariant measure $dz$ on $Z$ to left Haar measure on $B$. Assume $dz$ is finite on compact sets and positive on nonempty open sets. Suppose a nonnegative measurable weight satisfies
$$
(z\mapsto a(x)z)_*dz=w(x)\,(z\mapsto za(x))_*dz.
$$

`sectionQuotientMap` sends $(x,k)$ to $Za(x)k$. For any quotient measure compatible with left Haar measure on $G$ and $dz$, `exists_eq_smul_sectionQuotientMap` expresses that measure as a positive multiple of the image of $w(x)\,dx\,dk$, where $dk$ is left Haar measure on $K$. This is the integration step for the diagonal section in Jordan coordinates.

For a nonnegative measurable test on the quotient, lift it to $G$ and multiply by a normalizing function whose integral over each left $Z$-coset equals one. The compatible measure formula gives the integral on $G$. Apply `CompactFactorization.exists_pos_eq_smul_map_mul_prod` and integrate first in the $Z$ coordinate of the chart. Moving $a(x)$ across this coordinate introduces the factor $w(x)$. The quotient test is then constant on the fibre and the normalizing function integrates to one. This proves equality of measures, including the positive constant of compact factorization.
