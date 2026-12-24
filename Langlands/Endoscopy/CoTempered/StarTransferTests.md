# Bilinear transfer from finite systems of tests

`StarTransferTestsStatement` is an internal linear algebra criterion for the ordinary transfer diagram preceding Proposition C.4.1 in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C, pp. 171–173. It isolates what is needed on evaluations in order to construct a map compatible with the order-one Jacquet operators.

Let $F,G,J$ act on complex vector spaces $X,Y,W$, respectively. For indices $j$ let $e_j$ be linear evaluations on $W$ separating points, and $b_j$ bilinear evaluations on $X\times Y$. Assume two properties.

* For each $x,y$ there is a finite-dimensional subspace $V\subseteq W$ such that for any finite set of indices one can find $a\in V$ with $e_j(a)=b_j(x,y)$ for all those indices. The space $V$ is fixed before choosing the finite set.
* For each $j$ and finite sets in $W$ and $X\times Y$, one finite list of indices and complex coefficients expresses $e_j(Ja)$ in terms of $e_l(a)$ and simultaneously expresses $b_j(Fx,y)+b_j(x,Gy)$ in terms of $b_l(x,y)$ on the respective sets.

Then there exists a bilinear map $T$ with $e_j(T(x,y))=b_j(x,y)$ for every index and
$$
JT(x,y)=T(Fx,y)+T(x,Gy).
$$
The interpolation and descent conditions must be supplied for the chosen tests.
