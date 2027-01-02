# Counting poles in the tensor product with a GL string

`ComponentTensorOrderStatement` computes one of the two signed orders used in the scalar equation of AGIKMS, arXiv:2410.13504v3, Corollary 6.5.2 and §7. It is derived from the convention of Lemma 1.7.3 for the order of the Artin $L$-function at one and the block shifts of Appendix A.1.

Work over the Weil subgroup for a finite extension $E$ of a $p$-adic field $F$. The first parameter $\varphi$ has `InitialGLShape` with Weil factor $\tau$ and length $n$. This means its doubled twists are $n-1-2i$ for $0\le i<n$, all with trivial Deligne factor. In the scalar equation $\tau$ already incorporates conjugation. The second parameter $\chi$ has `InitialFamilyShape` with residual blocks $(a,c,d)$ in the multiset $\Delta$. Their Weil factors are $\rho_a$, doubled twists are $c$, and positive Deligne lengths are $d$.

The untwisted Weil factors are tempered and trivial on the Deligne group. On each occurring block `ComponentWeilLine` requires that $\rho_a$ be irreducible on the Weil subgroup and gives an irreducible Weil model $\sigma$ of the contragredient of $\tau$ there, via an invertible matrix. An invertible intertwiner between $\sigma$ and $\rho_a$ exists exactly when $b=a$ for the given label $b$. There is no self-duality assumption on the residual lines.

`ComponentPole` tests whether $k=n+c+d$ is even and $0\le k<2n$. Then

$$
\operatorname{ord}_{s=0} L(1+s,\varphi\otimes\chi)
= -\sum_{(a,c,d)\in\Delta} [b=a]\,[0\le n+c+d<2n]\,[2\mid n+c+d].
$$

`componentPoleCount` is the sum before negation, including each occurrence. This calculation concerns the individual order. The comparison with component characters requires additional data.
