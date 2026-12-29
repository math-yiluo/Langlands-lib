# Sobolev estimates from isotypic operator norms

`BlockSobolevStatement` is a criterion for the finite-vector estimate in
`WeightedDecayStatement`. It is derived from the compact-type decomposition
and the graph construction in `ClosedBlockWeightStatement`. The intended
application is the growth estimate behind Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, V.1.2, pp. 470–471, (2).

Let $\pi$ be a unitary admissible Hilbert representation of a real reductive
group with maximal compact subgroup $K$. The statement supplies the algebraic
isotypic decomposition of the $K$-finite vectors $F$, with finite-dimensional
blocks $F_i$ and continuous projections $\ell_i$ on the Hilbert space
extending the algebraic projections. For any endomorphisms $M_i$ of $F_i$
it supplies a closed weight $W$ whose domain contains $F$ and whose graph is
exactly the set of pairs $(x,y)$ with $\ell_i y = M_i\ell_i x$ for every $i$.

Suppose that an enveloping element $z$ acts on each $F_i$ by a scalar $c_i$.
Admissibility allows us to express the action on these vectors through the
smooth vectors in the exponential chart. For $n\geq 0$ integral and $C\geq 0$,
the following conditions are equivalent.

* On the smooth $K$-finite vectors, $\|Wx\|\leq C\|d\pi(z^n)x\|$.
* For every $i$, $\|M_i\|\leq C |c_i|^n$.

Testing on a single type gives necessity. For sufficiency the key point is
orthogonality in the original unitary norm. Squaring and summing keeps the
same $C$ regardless of the number or dimensions of the types. No inversion
of $c_i$ is required. The criterion leaves the choice of $z$ and the
estimates on the actual intertwining operators as separate hypotheses.
