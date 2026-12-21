# A neighborhood in an exponential conjugacy orbit

`Langlands.Endoscopy.Tempered.ExponentialOrbitStatement` is a local criterion for a subset $s$ of a finite-dimensional normed space $V$ to contain a neighborhood of $x\in V$. Work over a complete, nontrivially normed ultrametric field $F$ of characteristic zero. Let $A$ be a complete normed $F$-algebra, $P$ a normed $F$-space, and $i:P\to A$ and $j:V\to A$ continuous linear maps with $j$ a topological embedding. All spaces have universe level zero.

Suppose every $j(v)$ is of the form $j(x)i(y)-i(y)j(x)$ for some $y\in P$. Suppose also that for all $y$ sufficiently close to zero,
$$
\exp(-i(y))j(x)\exp(i(y))\in j(s).
$$
Then $s$ is a neighborhood of $x$ in $V$.

This is an auxiliary consequence of the inverse function theorem. In studying nilpotent orbital terms motivated by [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), the intended application takes $V$ to be a filtration step and uses the commutator calculation to obtain a relatively open part of the orbit there. The criterion does not assert openness in the ambient algebra.
