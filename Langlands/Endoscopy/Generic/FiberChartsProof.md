# Proof of the product chart reduction

`fiberCharts` proves `FiberChartsStatement`. This supplies the finite partition
step for the fiber calculation modeled on Varma, *On descent and the generic
packet conjecture*, Theorem 4.5 and Proposition 4.8(a), pp. 127–128.

Compactness induction gives a clopen neighborhood on which every compact open
subset has the desired partition. In the union step, split a compact open
set by intersecting with the first neighborhood and taking the difference.
Both parts remain compact open. Local neighborhoods exist by the compact open
basis and the chart hypothesis.

In a single chart, `compactOpenRectanglePartition` decomposes the image into
disjoint compact open rectangles. Apply `commonCompactOpenBiInvariance` to
the indicator of each second factor. `rightInvariantExpansion` then writes
its support as a finite disjoint union of left cosets of a compact open
subgroup $J$. The inverse chart is injective on its target, so disjointness
survives both refinements.

For the inverse image $W$ of $U\times gJ$, the image under $p$ is $U$.
For $z\in W$ with second coordinate $v\in gJ$, the chart rule shows that
$a(z,j)\in W$ implies $vj\in gJ$. Conversely, if $vj\in gJ$, the pair
$(p(z),vj)$ has a preimage $z'\in W$. The reverse implication of the
chart rule gives $a(z,j)=z'$. Since $g^{-1}v\in J$, the condition $vj\in gJ$
is equivalent to $j\in J$ by cancellation in the subgroup.
The density hypothesis evaluates $\delta\alpha(W)$ as the product of the
masses of $U$ and $gJ$. Left invariance replaces the latter by $\nu(J)$,
giving $\nu(J)\mu(p(W))=\delta\alpha(W)$ in real-valued measures.
Only the source pieces need to be disjoint.
