# An unnormalized Pfaffian in paired coordinates

`Langlands.Endoscopy.Tempered.PfaffianSumStatement` is an auxiliary
linear algebra result for the even orthogonal case of the regular orbital
comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. A determinant-one invariant in half the matrix size is useful
alongside traces of powers. The construction comes from alternating the
product of bilinear pairings in all the input vectors.

For a field $F$ and finite sets $J,I$ with a bijection
$e:J\times\{0,1\}\to I$, write $P(A)$ for `pfaffianSum e A`, defined by
$$
P(A)=\sum_{\sigma\in S_I}\operatorname{sgn}(\sigma)
\prod_{j\in J} A_{\sigma(e(j,0)),\sigma(e(j,1))}.
$$
The sum retains all orders and orientations of the pairs. For **every**
$I$-by-$I$ matrix $A$ over $F$, every matrix $g$ of that size and $c\in F$,
$$
P(g^t A g)=\det(g)P(A),\qquad P(cA)=c^{|J|}P(A).
$$
No nonsingularity or skew symmetry is required for these identities.
