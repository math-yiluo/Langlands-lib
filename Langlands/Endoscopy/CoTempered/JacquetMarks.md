# The marked summands in the two Jacquet steps

`JacquetMarksStatement` gives the same-type marking comparisons in `JacquetLiftA` and `StarLiftB` when both sides have packet presentations. It isolates the use of an embedding in §§7.4–7.5 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 129–132. The passage to the dual occurrences uses the exchange underlying Lemma C.2.3, p. 168, via `JacquetRun.Transport`.

The inputs include ambient data with their laws and derivative inputs on both sides. Let $d$ be the bottom length, $m$ its multiplicity and $s=(t-d)/2$ for top length $t$. A single choice of markings works in both implications. The comparison of their duals is required only at odd GL length with the GL label absent from the original inducing parameter. Then the removal label differs from the GL label because the block of length $d$ is present.

`JacquetEmbedding N a b d k s` specifies an irreducible representative of class $a$ embedded in the induction of the ordered GL product with $k$ copies at exponent $(1-d)/2$, one at each successive exponent down to $(1-d)/2-s$, and a finite-length GL factor whose own induction is irreducible of class $b$. The one-step multiplicities on the given range are read by $N$. Here $a,b$ are the ambient classes of the two marked summands. `JacquetWordStatement` supplies the coefficient needed by `Transport`.

* In (a) use $k=m$ and the indicated $s$. Every successful ascent from the first marked dual ends at the second. The case $t=d$ includes no higher steps.
* In (b) assume `Previous` and use $k=m-1$ with zero higher steps. The predecessor of the first marked dual is the second.

The embedding in each implication is a hypothesis only in the odd, absent case. The statement does not construct the smaller packet presentation or address an endpoint without one.
