# Discrete trace weights for fixed outside models

`KPPacketLabelWeightStatement` works with the number field cover of rank at least two, a finite right invariant measure on its automorphic quotient and a faithful character of the kernel. The local projections are local homeomorphisms and the lifted levels are open almost everywhere. Fix one genuine discrete summand $V$. There is a finite exceptional set depending on this data. Take any finite set $S$ of finite places containing it, with compatible split topologies on the twisted covers at $S$ and arbitrary Haar measures there.

Let $C$ be a pairwise orthogonal family of irreducible subrepresentations of the right action and $d$ a real label on subspaces. On the closed sum $F_a$ of the genuine members of $C$ labelled $a$, use the finite action through the restricted product with archimedean coordinates deleted, and the continuous action of the pure archimedean subgroup. The statement supplies norm preservation and the required continuities.

For any manifold test $t$ on this subgroup with a Borel measure finite on compact sets, and a tuple $f$ of Schwartz–Bruhat tests at $S$, define $T_a(t,f)$ on $F_a$ by applying in order

1. the fixed-vector projection for the level families equal to the identity at $S$,
2. $L_a(t)^*L_a(t)$ for the integrated archimedean action,
3. the product of the integrated local tests in `Finset.univ.toList` order using the inverse twisted cover identifications.

Assume all these operators are trace class. For each genuine $X$ in $C$ sharing an irreducible admissible isotypic model with $V$ at every finite place outside $S$, there exists a continuous irreducible unitary archimedean occurrence $W$ in $X$. For any irreducible admissible isotypic models $\tau_p$ of $X$ at $S$, the integrated action $Y(t)$ on $W$ has trace-class square $Q(t)=Y(t)^*Y(t)$. The diagonal trace weight at $X$ of $T_a(t,f)$ extended by zero equals

$$
\mathbf{1}_{d(X)=a}\left(\prod_{p\in S}\Theta_{\tau_p}(f_p)\right)\operatorname{tr} Q(t).
$$

This is the covering contribution to a moment at a fixed real label. Its origin is the spherical line bound away from an exceptional set, the factorization of the compressed trace on a single summand and the identity `kpDiscreteTraceWeight_label` for extension from a label space.
