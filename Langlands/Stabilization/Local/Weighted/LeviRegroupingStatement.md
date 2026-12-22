# Regrouping the proper terms of a germ expansion

`LeviRegroupingLaws` isolates the finite calculation and cancellation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.5(3)–(6), pp. 265–267 and II.2.6(3)–(4), pp. 268–269. Only proper ambient Levi spaces occur in $L$. The maximal term is recorded separately by `WeightedExpansion`.

Let $X(t,l)$ be the transferred contribution before multiplying by the ambient factor, $h_l(u)$ the transferred lower germ, and $J_l$ the weighted operation from $l$ to the ambient group. Assume that each elliptic Levi parameter has nonzero center index. Assume also that near the given classes the sum on each elliptic fiber at $l,u$ is $J_l(h_l(u)(\delta))$. In II.2.6 the fiber identification uses the definition of the endoscopic integral. In II.2.5 it uses the defining recursion at $l=M$ and the inductive comparison at $l\ne M$. These identifications and the description of the indexing sets are inputs to the calculation.

The sum of the ambient contributions then agrees near the classes with the proper sum $P$ formed by applying each $J_l$ to the lower combination at $l$. This gives two consequences.

1. If the proper term $R$ of an expansion is the ambient sum near the classes, it may be replaced by $P$.
2. In the stable calculation, take $m=1$ and an elliptic identity parameter $e$ of index one projecting to elliptic parameters. Suppose $R$ agrees with $P$ near the classes, and a second expansion has proper term equal there to the sum omitting $e$. The difference of the two expansions has proper term $\sum_l X(e,l)$ and maximal term the difference of the maximal terms.

The near-equalities of proper terms are distributional. The two expansions themselves allow different neighborhoods for different tests. No stability of a maximal term is assumed in the subtraction.
