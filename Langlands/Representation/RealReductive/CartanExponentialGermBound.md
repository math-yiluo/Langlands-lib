# Bounding exponential sums from their germs

The motivating application is the exponent inequality in Knapp, *Representation Theory of Semisimple Groups* (1986), p. 435, (12.17), and the bound in Theorem 12.26(a), p. 462. This module isolates an elementary estimate. It assumes local expansions and inequalities on their rates. It uses no character theory to obtain those hypotheses.

Fix a finite family $L_j$ of real-linear maps from a real normed space $V$ to $\mathbb C$. Repetitions are allowed. The auxiliary definition `cartanGroupedCoefficient` sums $c_j$ over the fiber $L_j=\ell$. It is the coefficient that occurs when one regroups the sum $\sum_j c_j \exp(L_j x)$ by distinct exponents, as proved by `schmidCartanWallExpansion_grouped` via finite summation over fibers.

Suppose $f$ agrees in an ambient neighborhood of each point of a preconnected set $S$ with such a sum. Two choices at one point agree on a nonempty open set. The fiber sum lemma in `SchmidCartanWallMatching` then gives equal grouped coefficients at each exponent in the list. Outside the list both coefficients vanish. Fix a choice at one point. Points admitting a germ with the same grouped coefficients and points admitting one with different grouped coefficients form disjoint open sets covering $S$. Preconnectedness therefore gives `cartanGroupedCoefficient_eq_of_preconnected`, even if $S$ has empty interior.

For `exists_bound_of_cartanExponentialGerms`, assume also that $V$ is finite dimensional and that each $x\in S$ admits a choice of coefficients and a point $y$ in a fixed compact set $K$ with $\operatorname{Re} L_j x \leq \operatorname{Re} L_j y$ whenever $c_j\ne 0$. The empty set has bound zero. Otherwise fix grouped coefficients $b_\ell$ at a base point. Every nonzero $b_\ell$ has a nonzero summand in the local choice at $x$, so its exponent satisfies the same inequality. The triangle inequality bounds $\lVert f(x)\rVert$ by

$$\sum_{\ell\in\operatorname{im} L}|b_\ell|\exp(\operatorname{Re}\ell(y)).$$

Finite dimensionality gives continuity of the linear forms, hence compactness bounds this finite sum uniformly.
