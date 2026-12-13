# Witt sums of families of Cartier series

For a prime $p$ and a commutative ring $R$, let $B$ be `Family p R`, the ring of Cartier series with coefficients in the eventually constant sequences over $R$. Write $e_i$ and $e_\infty$ for evaluation at $i$ and at the eventual value, respectively. `WittSumsStatement p R` asserts that for every $x\in W_p(B)$ with $W_p(e_\infty)x=0$ there is $y\in W_p(B)$ such that for every natural number $n$,
$$
 W_p(e_n)y=\sum_{i=0}^{n-1} W_p(e_i)x.
$$
The empty sum requires $W_p(e_0)y=0$. Each Witt coordinate of the partial sums thus has a common reverse well ordered support bound across the stages, and each series coefficient eventually stabilizes in that coordinate.

This auxiliary assertion lifts the ordinary sum construction of `CartierSeriesLimits` through the successive Verschiebung quotients. It is motivated by the stabilization problem in Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter II, §6, pp. 111–113 and the pairing in Chapter III, §5.2, pp. 155–157. Here the index of the Witt coordinate ranges over all natural numbers.
