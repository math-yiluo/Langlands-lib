# Positive subgroups and compact indices

The measure comparison in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, requires control of the torus normalizations. This module gives a group theoretic step for computing a compact index using the positive part of a torus. It does not require an unramified model of the torus.

`CentralProjection.PositiveLevel p U` specifies a subgroup whose elements are precisely the \(x\in U\) with \(x^{p^k}\to 1\). Its `order` is the relative index in \(U\), with the usual zero convention for infinite index. The constructor `of_commute` uses the power law for commuting elements and continuity of multiplication and inversion. The lemma `prod` tests membership in the product level by a single convergence condition on pairs.

Suppose the ambient Hausdorff topological group has an open pro-\(p\) subgroup. Its intersection with \(U\) lies in the positive level by convergence of powers. Thus the level is open in \(U\), and has finite index if \(U\) is compact. In a totally disconnected ambient group this level is then itself pro-\(p\). Indeed it is closed in the compact subgroup and its elements satisfy the power criterion for a compact subgroup to be pro-\(p\).

For rational points over a nonarchimedean local field with an integral model, `finite_order` and `pow_bijOn` use the first congruence subgroup as the open pro-\(p\) subgroup. On the positive level of any compact subgroup the \(n\)-th power map is bijective for \(n\) prime to the residue characteristic, by `proPPower`. No assertion of multiplicativity of that power map on a noncommutative group is needed.
