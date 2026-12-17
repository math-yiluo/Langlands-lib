# Support along a twisted Jordan orbit

`JordanSupportStatement` is the pointwise unit calculation used in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§4.2 and
4.4, pp. 142 and 145. It is derived from the commuting decomposition and
the two equal descriptions of the twisted unit as a coset. See also
*L’endoscopie tordue n’est pas si tordue, intégrales orbitales*,
manuscript §5.2, pp. 55–56, and Lemma 5.7(i), pp. 65–66.

Let $B$ be a bitorsor for a topological group $G$ with a realization in
an overgroup $H$ via $i$ on $G$ and $j$ on the bitorsor. Write $U$ for
the twisted coset of the compact open subgroup $K$ and $1_U$ for its
complex characteristic function `TwistedUnit.test`. Suppose
$\delta=u\eta=\eta u$, with $j(\eta)$ of finite order prime to $p$ and
$u^{p^n}\to 1$. Here any positive integer $p$ suffices.

* If $\delta\in U$ and some positive prime-to-$p$ power of $j(\delta)$
  belongs to $i(K)$, then $u\in K$ and $\eta\in U$.
* If $\eta\in U$, write $\alpha=\operatorname{Ad}(\eta)$ for `B.ad η`.
  Then $1_U(x^{-1}\delta x)\ne 0$ is equivalent to **both**
  $x^{-1}\alpha(x)\in K$ and $x^{-1}ux\in K$. For $x$ centralizing
  $\eta$ the value is exactly $1_K(x^{-1}ux)$.

The first clause separates the input about powers in the chosen chart
from extraction of the two factors. The fixed coset condition in the
second clause is the input to the neutral fixed-group assertion of
`IntegralFixedStatement`. Identifying the remaining test with a Lie
lattice condition also requires the exponential and its naturality.
This module states the two clauses independently of those geometric results.
