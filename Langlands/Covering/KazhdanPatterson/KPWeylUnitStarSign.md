# The sign at a power with unit Weyl factor

`kpWeylUnitStarSign` proves `KPWeylUnitStarSign`. Let $g$ belong to the standard maximal compact of a general linear group over a nonarchimedean local field in which $2$ is a unit. Suppose that $n$ is even, $g^n$ is regular semisimple, and the normalized Weyl factor of $g^n$ is one. Then the star sign of $g$ is one. This criterion applies when `kpTorsionCoordinateWeyl_pair` expresses the powered Weyl factor as a product of rank-one factors.

As in `KPTraceUnitRootSums`, diagonalize $g$ over the splitting field of the characteristic polynomial of $g^n$. Applying `diagonal_bound` both to $g$ and to its inverse gives norm one for each eigenvalue $d_i$. By `map_weylDiscriminant_eq_prod_of_conj`, the product of the norms of $1-d_i^n/d_j^n$ over ordered pairs of distinct indices equals one. Each norm is at most one by the ultrametric inequality, so each equals one.

On units the power map does not increase distance, as follows by induction from the ultrametric inequality. Since $n$ is even, applying this to $d_i$ and $-d_j$ gives $1\leq |d_i+d_j|$ for distinct indices. The reverse bound follows from the ultrametric inequality, and for equal indices the sum is a unit because $2$ is. The split sign criterion `kpStarSign_eq_one_of_split` of `KPCoprimePowerStarSign` now gives the conclusion.
