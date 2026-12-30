# Projecting the grading element

In `grading`, let $U$ be the sum of the strictly positive integral
eigenspaces of $\operatorname{ad}H$. The derivation identity gives
$[E_i,E_j]\subseteq E_{i+j}$. Induction on submodule sums shows
$[X,U]\subseteq U$ and $[X,H]\in U$.

Semisimplicity of $\operatorname{ad} X$ provides an invariant complement
$W$ to $U$. Write $H=u+Y$ with $u\in U$ and $Y\in W$. Then $[X,Y]$
lies in $U$ by the two inclusions and in $W$ by invariance, so it is zero.

The eigenvalues of $\operatorname{ad} H$ form a finite set, and natural
numbers embed in the ground field. Choose the largest natural number
$n$ with $E_n\ne 0$. It is positive by hypothesis. Every positive
integral eigenspace commutes with $E_n$, since a nonzero bracket would
exhibit a larger eigenvalue. The same holds for their sum. Thus for
$0\ne Z\in E_n$ we have $[Y,Z]=[H,Z]=nZ$.
