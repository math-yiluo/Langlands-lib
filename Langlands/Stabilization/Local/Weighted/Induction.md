# Local simultaneous induction

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.1, printed pp. 184–185, gives the non-archimedean rule.
V.1.1, printed p. 468, gives the real rule including the additional
case of a $K$-triplet. `TripletKind` separates these cases. The
dimension $d$ is $\dim G_{\rm SC}$, taken on a component in the
$K$-case.

| Current kind | Earlier triplets allowed by `TripletPrior` |
| --- | --- |
| `quasiSplitInner` | Quasi-split inner triplets of dimension less than $d$ |
| `other` | Ordinary triplets of dimension less than $d$ and quasi-split inner triplets of dimension $d$ |
| `kTriplet` | $K$-triplets of dimension less than $d$ and quasi-split inner triplets of dimension at most $d$ |

Here ordinary means a single triplet, which can be twisted. In the
non-archimedean rule of II.1.1 the first two rows suffice. The third
row records the additional rule in V.1.1 without giving a $K$-triplet
access to the entire second row.

`WeightedIH` applies this relation to a family of assertions $P(t,M)$
where $t$ ranges over the relevant triplets and $M$ over their Levi
spaces. One may use all assertions for all Levi spaces of earlier
triplets. Within $t$ one may use them at every strictly larger Levi
space $L\in\mathcal L(M)$, $L\ne M$. This second clause compares Levi
spaces only within the very same triplet. `WeightedStep` universally
quantifies the implication from these hypotheses to $P(t,M)$.

`tripletRank` is an auxiliary measure for justifying the outer recursion.
It takes the value $2d$ in the first row and $2d+1$ in the other rows.
Only `TripletPrior` specifies the allowed hypotheses. A smaller numerical
rank alone would allow additional cases. The definitions are independent
of the realization of triplets. An application must supply the actual
classification, dimensions and strict Levi enlargement relation and use
the full range of triplets required by the assertion.
