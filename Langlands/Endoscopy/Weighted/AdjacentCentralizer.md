# Adjacent root projections of the centralizer cochains

For the Weyl comparison of the torus pairing in Mœglin–Waldspurger
I.6.3(13), consider a reflection $s$ on an adjacent pair. The following
computations test the centralizer cochains against the
[adjacent root kernel](AdjacentKernel.md). All conditions on the
inversion sets, their parameters and the pinned representatives are
explicit hypotheses.

`Inversions` describes a product of folded coroots on a finite set.
Assume the two adjacent projections $\alpha,\beta$ agree on each
coroot, and a permutation induced by reflection changes the first
projection to the inverse of the second. The combined parameter at
an index is constant under this permutation. The product has trivial
projections when the coefficient group admits square roots. Indeed,
apply a single square root function to all parameters. For the new
product the projections agree, and reindexing makes them inverses.
Squaring recovers the original product, proving `product_mem` even
when the permutation has fixed points.

A `PinnedVector` specifies a family parametrized injectively by the two
weights, as for a vector with nonzero simple root components in each
block. An element of the torus fixes the distinguished vector exactly
when both projections are one. Suppose $n$ and $m$ carry a common
source vector to that vector. Multiplying the two representatives on
the left by inversion products $r$ and $r'$ as above preserves this
property. Hence a torus element represented by
$r n(r'm)^{-1}$ fixes the distinguished vector. `PositiveProduct.mem`
combines this observation with triviality of the distinguished auxiliary
coordinate.

`PositiveProduct.adjusted` assumes such presentations on the part of
the centralizer preserving the positive root. Suppose $x_s=u^2$ with
$s(u)=u^{-1}$ and $u$ fixed by this positive part. Multiplying by the
boundary of $u$ makes the cochain at $s$ trivial and leaves the positive
part unchanged. Every remaining $g$ commuting with $s$ has $gs$ in
the positive part, and the adjusted cycle equation gives the same
cochain value at $g$ and $gs$. This proves the kernel condition on the
whole centralizer. `Orientation.of_pair` obtains the required case
split from the action on the pair of opposite roots.
