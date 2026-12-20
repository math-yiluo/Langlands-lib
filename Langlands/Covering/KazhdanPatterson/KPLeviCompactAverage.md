# Nonzero compact averages from a product of locally compact groups

`IsBlockQuotient j q` means that a continuous surjective homomorphism
from $J\times\prod_i D_i$ to $M$ maps each individual $D_i$ onto the image
of $j_i:G_i\to M$. The index set is finite. This allows a change of the
groups used to perform the integrations. For example, one can retain a
witness for a power condition in a factor $D_i$ while forgetting it in $M$.
Any tuple with trivial $i$-th block commutes after mapping with the whole
image of $j_i$, by lifting elements to the $i$-th coordinate.

`IsBlockQuotient.compactBlockTest` applies to second countable locally compact
Hausdorff groups $J,D_i,M$ and an isometric representation of $M$ on a
nontrivial complex Hilbert space with continuous orbits. Assuming compact
integrated action for Haar measure on $M$, it proves `HasCompactBlockTest`
for the restricted actions along all $j_i$.

Choose $x\ne 0$. By continuity, there is a product of compact neighborhoods
of the identities on which $\|\rho(q(t))x-x\|<\|x\|/2$. Restrict the product
Haar measure to this rectangle. It has finite positive mass $m$, and the
average of the orbit differs from $mx$ by at most $m\|x\|/2$. Hence the
operator is nonzero by `blockActionAverage.map_ne_zero`. It is compact by
`HasCompactIntegratedAction.map_average`. Restriction to the rectangle is
the product of the individual restrictions, so `blockActionAverage.compactBlockTest`
applies separately to all blocks. This derives the criterion from the
integration and factorization results of `KPLeviIntegratedCompact` and
`KPLeviActionAverage`.
