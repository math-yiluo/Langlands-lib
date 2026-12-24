# A common Jacquet action on functions of tests

`StarDistributionDescentStatement` is a linear algebra reduction for the ordinary transfer diagram before Proposition C.4.1 in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, pp. 171–173](https://arxiv.org/abs/2410.13504v3).

Let $F,G$ act on complex vector spaces $X,Y$ and $J$ on the free complex vector space on $U$. Given linear evaluations $e_j$ on this last space and bilinear pairings $b_j$ on $X\times Y$, indexed by $j\in R$, write $E(a)(j)=e_j(a)$ and $T(x,y)(j)=b_j(x,y)$.

`Descent` requires that for every $j$ and finite families of basis indices $p$ and pairs $(x,y)$, a single finite list of tests $q_l$ and coefficients $c_l$ gives both expansions
$$
e_j(J\delta_p)=\sum_l c_l e_{q_l}(\delta_p),\qquad
b_j(Fx,y)+b_j(x,Gy)=\sum_l c_l b_{q_l}(x,y)
$$
on the given families. The list may depend on both families.

Then there exists a linear operator $K$ on all complex functions on $R$ such that $K E=E J$ and $KT(x,y)=T(Fx,y)+T(x,Gy)$. This requires neither separation by tests nor a spectral realization of each tensor. The finite descent identities remain hypotheses.
