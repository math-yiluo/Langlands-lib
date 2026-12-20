# Two GL derivative strings for highly non-tempered summands

`HNTRunsStatement` iterates the single-line calculation of `MixedPointsStatement` in the two ranges of Lemma 7.1.3, pp. 121–122 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3.

Use integral coordinates $y$ on the line of $\rho|\cdot|^{x+y}$. Write $D(c,r)$ for the multisegment consisting of two copies of each point from $c$ to $c+r-1$. The order prescribed by the combinatorics at a coordinate is the number of unmatched segments ending there. After shortening those segments, move one step to the right. `Orders k l a y` requires the order $k$ in each of $l$ steps from $a$ starting at $y$. `Run` requires a sequence of multisegments with the corresponding `Highest` relations on Langlands heads. A run of length zero has no conditions.

* If $y+l\le c$, the orders of $a$ give a run on $a+D(c,r)$ with the same order and length. At each step the added points stay fixed and the old part changes by the prescribed shortening.
* If $l\le r$ and there are no unmatched endings of $a$ below $c+l$, there is a run of length $l$ and order two from $c$ on $a+D(c,r)$. The multisegment at step $j$ is $a+D(c+j,r-j)$.

This formulation gives the highest left derivatives on GL heads on one cuspidal line. A comparison with classical Jacquet modules is needed to infer occurrences for the Aubert dual.
