# Counting the kernels in centralizer descent

`centralizerIndex` proves `CentralizerIndexStatement` for the center diagram,
the two finite parameter sets and the complex module in independent universes.
It gives the finite calculation in C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), III.7.1,
(11) and (13)–(14), printed pp. 397–399.

## Kernel orders and normalization

Write $k(f)=|\ker f|$. For $G\xrightarrow{f}H\xrightarrow{g}K$ with $f$
surjective, `ker_comp_card` chooses a section $r$ of $f$ as a map of sets.
The maps

$$
x\longmapsto \bigl(x r(f(x))^{-1},f(x)\bigr),\qquad
(a,b)\longmapsto a r(b)
$$

are inverse bijections between $\ker(g\circ f)$ and $\ker f\times\ker g$.
Indeed $f(r(b))=b$ gives both the kernel conditions and the cancellations.
Taking `Nat.card` gives $k(g\circ f)=k(f)k(g)$ without requiring finite
ambient groups.

`CentralizerSquare.product` applies this count to `datum`, `descend` and
`compare` on the left of the diagram on p. 398, and to `project` and `lower`
on the right. Only `datum`, `descend` and `project` need to be surjective.
The composites agree by `square`. Their kernel orders therefore satisfy

$$
k(\mathrm{datum}) k(\mathrm{descend}) k(\mathrm{compare})
= k(\mathrm{project}) k(\mathrm{lower}).
$$

In the normalization of pp. 398–399 the left orders are $i^{-1},e^{-1},c$,
where $i$ is the elliptic endoscopic weight, $e$ the stable descent factor
and $c$ the nonstandard comparison constant. The right orders are $d$ and
$\bar i^{-1}$, with $\bar i$ the weight of the barred datum (`lowerWeight`).
Taking reciprocals in $\mathbb C$ gives $i e c^{-1}=d^{-1}\bar i$.
All terms retain the same Haar coordinates.

## Regrouping the restricted sum

Let $p:S_J\to\bar S_J$ be the given surjection of restricted parameter sets
from p. 397. For $j\in\bar S_J$ put $U_j=\{s\mid p(s)=j\}$ and $d_j=|U_j|$.
For each $s\in U_j$, the assumed equivalence of the fibre with the kernel of
`(D s).project` identifies its order with $d_j$. The lower weight at $s$ is
$b(j)$ by hypothesis. Thus each summand in $x(j)$ in (13) is $d_j^{-1}b(j)$.
Surjectivity gives $d_j>0$, so the sum of the $d_j$ equal terms is $b(j)$,
which is (14). This argument uses only the size of the particular fibre.

Finally `Finset.sum_fiberwise_of_maps_to` partitions the sum in (11) by $j$.
On $U_j$ the vector $\sigma(p(s))$ equals $\sigma(j)$. Distributing scalar
multiplication over the fibre sum gives

$$
\sum_{s\in S_J} (i_s e_s c_s^{-1})\,\sigma(p(s))
= \sum_{j\in\bar S_J} b(j)\,\sigma(j).
$$

The argument works for any family in a complex module, including the
coefficients in (11). Constructing the center diagram and the fibre
equivalences from the endoscopic data lies outside this calculation.
