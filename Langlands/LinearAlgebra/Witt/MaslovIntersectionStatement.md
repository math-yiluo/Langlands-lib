# The intersection description of the Maslov class

`Langlands.Witt.MaslovIntersection` states Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.2, Lemma A.2.3 (p. 75). Let $V$ be a finite-dimensional symplectic space over any field of characteristic different from two. For three Lagrangian subspaces $L,M,N$, put $W=M\cap(L+N)$.

The assertion gives a symmetric bilinear form $b$ on $W$ satisfying
\[
b(x,y)=\eta(x_1,y_3),\qquad x=x_1+x_3,\quad y=y_1+y_3,
\quad x_1,y_1\in L,\quad x_3,y_3\in N.
\]
The equation is required for **every** choice of decompositions. Such decompositions exist by membership in $L+N$, so the equation also determines the form uniquely. Its kernel, viewed in $V$ by the inclusion of $W$, is $(L\cap M)+(N\cap M)$. The class of the quadratic form $x\mapsto b(x,x)$ equals `maslov η L M N`. In particular this is diagonal evaluation with no extra factor of two. No transversality is assumed. This file states the result without proving it.
