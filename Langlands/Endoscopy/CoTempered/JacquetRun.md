# Two orders of negative Jacquet extraction

`JacquetRunStatement` formulates the use of Aubert exchange in §§7.4–7.5 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 129–132. It is derived from the pattern of Lemma C.2.3, p. 168, and the packet derivatives of §C.4, pp. 174–175.

Let $d=2x+1$, $t=2y+1$, $k=(t-d)/2$ and let $m$ be the multiplicity at $d$ on the removal line. `JacquetRun` assumes a permutation of the irreducible classes in the table exchanging the negative Jacquet operators with the positive ones at lengths at least two. On each of the two packet cases its inverse acts by the specified duality. `inducingClass` is the original inducing member and `ambientClass` the marked summand. The packet criterion and odd derivative rule enter as explicit implications.

* In (a), `string` takes the undivided power of order $m$ at $d$, followed by one operator at each of $d+2,\dots,t$. If the positive ascent carries the first inducing occurrence to the second, the negative string gives the second inducing class with multiplicity $m!$ and no other constituent. For $t=d$ this uses only the initial power.
* In (b), assume `Previous` for the table. If the positive derivative of order $m-1$ carries the first inducing occurrence to the second, the negative power of this order gives the second inducing class with multiplicity $(m-1)!$ and no other constituent.

In each branch assume the ambient laws at the first case and that the removal line differs from the GL line. A nonzero coefficient of the second marked summand in the negative extraction then identifies the positive output with its assigned tempered dual. In (a) the identification is conditional on a successful positive ascent. In (b) existence of the output is included. The statement leaves the nonzero coefficient and all representation-theoretic inputs as hypotheses.
