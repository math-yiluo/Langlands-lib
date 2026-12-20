# Negative coordinates of the highly non-tempered standard module

`JacquetHead.project` relates Definition 6.4.1 to the GL calculation of Lemma 7.1.3 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 109–110 and 120–122. Take a line of cuspidal labels and coordinates $x+j$ on that line, with $2(x+z)+n=1$ for an integer $z$. In the opposite multisegment, a segment of length $a$ and twice-midpoint $m$ has first exponent $(m-a+1)/2$. Its initial coordinate is therefore
$$j=z+(n+m-a)/2.$$
The projection keeps the segments on the line for which this is integral. It records the interval from $j$ through $j+a-1$ with every multiplicity.

`project_add` follows by distributing the opposite map, filtering and reindexing over multiset addition. For `project_hnt` the added segments have Deligne length one and the chosen line contains their dual cuspidal label. After passing to the opposite multisegment their twice-midpoints are $1-n+2i$ for $0\le i<\lfloor n/2\rfloor$. The filter retains each and the coordinates are the points $z+i$. Splitting the range at its first index identifies two copies of this multiset with `MixedPoints.doubled`, also for $n=1$.

`Action` records compatibility of the inverse permutation of table classes with the duality assigning the co-tempered packet. For an assigned row, `preimage` identifies the inverse image of the individual tempered label with the corresponding co-tempered label. The assignment gives equality of representation labels after transport. The group equality used in `Swap.old` gives equality of the dependent pairs. This applies both to the inducing representation and to the summands of the induction.
