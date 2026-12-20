# Local product coordinates for fiber volumes

`FiberChartsStatement` derives `FiberVolumes` from `FiberCharts`. This is a
geometric reduction of the pushforward and fiber calculation in Varma,
*On descent and the generic packet conjecture*, Theorem 4.5 and Proposition
4.8(a), pp. 127–128. It isolates the passage from product charts to finite
partitions in the setting of `TwistedSubmersionStatement`.

Let $X,Y$ be locally compact, totally disconnected Hausdorff spaces with
measurable structures and measures $\alpha,\mu$. Let $H$ be a second countable
locally compact totally disconnected Hausdorff group with Borel left Haar
measure $\nu$. Fix $D\subseteq X$, maps $p:X\to Y$ and $a:X\times H\to X$,
and a real scalar $\delta$. Each point of $D$ must have an open chart $e$ with
source in $D$ and open target in $Y\times H$, with the following properties.

* Its first coordinate equals $p$.
* For source points $z,z'$ and $j\in H$, $a(z,j)=z'$ if and only if
  $e(z')=(e_1(z),e_2(z)j)$.
* For every compact open $W$ in the chart source,
  $\delta\alpha(W)=(\mu\otimes\nu)(e(W))$ in real-valued measures.

Then each compact open subset of $D$ has a finite disjoint partition by
compact open pieces $W$ with open images $p(W)$. Each piece admits a compact
open subgroup $J$ such that, for $z\in W$, $a(z,j)\in W$ exactly when $j\in J$,
and $\nu(J)\mu(p(W))=\delta\alpha(W)$ in real-valued measures. The images
of the pieces may overlap. Existence of the charts and the change of variables
formula are hypotheses. Only the local coordinate rule above is needed for $a$.
