# Small values of an equivariant function on a lattice

`inertia_estimate` isolates the arithmetic argument behind the strict exponential radius $R$, where $0<R<1$ and $R^{p-1}=\|p\|$. The finite group acts on the lattice and has a normal $p$-subgroup with cyclic quotient. The hypotheses on the function $v$ allow both a character differential and a character value minus one.

The numerical bound implies that the lattice rank is below $\varphi(p)$. The order lemma in `LatticePeriod` then kills the action of the $p$-subgroup. A lift $\sigma$ of a generator of the quotient therefore generates the image on the lattice. Apply `exists_short_period` to the subgroups defined by $\|v(x)\|<1$ and $\|v(x)\|<R$. Their stability comes from equivariance and isometry. Multiplication by an integer dividing the order of the action preserves the norm on the first subgroup.

A counterexample would now give a vector $y$ with $R\leq\|v(y)\|<1$ fixed by $\sigma^m$, with $\varphi(m)$ at most the rank. The product of the $m$ successive values is fixed under the whole group since every action shifts these factors cyclically. Its norm is $\|v(y)\|^m$. The fixed element inequality gives $\|v(y)\|^{me}\leq R^{p-1}$, impossible since $me+1<p$.
