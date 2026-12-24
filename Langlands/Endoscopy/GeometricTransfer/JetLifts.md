# A criterion for a closed space of coefficients

The topology of the local space in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.5.2, p. 124, is described using
formal series. Vanishing up to a large enough order puts a series in a
given neighborhood of zero. `JetLifts` gives a criterion for recovering
such a topology and proving closedness from estimates on representatives.

Let $T:F\to\mathbb C^I$ be continuous linear, with $F$ a complex
topological vector space. `FiniteOrder T` says that each neighborhood
of zero contains the common kernel of finitely many of the coordinates.
By `finiteOrder_iff_inducing` this is equivalent to the topology being
induced by $T$. One direction uses the basic neighborhoods in a product.
For the other, choose $V$ open about zero with $V+V\subset U$ and a finite
set of coordinates whose common kernel is in $V$. The projection to those
coordinates maps $V$ onto an open subset of its finite-dimensional range.
If $x$ projects into that subset, choose $y\in V$ with the same projection.
Then $x-y\in V$ and $x\in U$.

Suppose a complete first countable complex topological vector space $E$
maps onto $F$ by a continuous linear map $P$, using the additive uniformity
on $E$. `SmallLifts P T` means that for each neighborhood $U$ of zero in
$E$ there is a finite set of coordinates such that if $T(Px)$ vanishes
there, the class $Px$ also has a representative in $U$.

This implies `FiniteOrder T` by taking preimages of neighborhoods in $F$.
It gives the same condition on $E/\ker P$, since equality of representatives
modulo the kernel is exactly equality under $P$. This quotient is complete
by the first countable group quotient theorem. The induced map from it to
the product induces the topology and hence the additive uniformity.
Its range is complete and therefore closed, and equals the range of $T$.
If $F$ is $T_0$, the induced topology also implies injectivity.
`SmallLifts.closedEmbedding` combines the conclusions. The argument works
for arbitrary index sets, with no initial openness hypothesis on $P$.
