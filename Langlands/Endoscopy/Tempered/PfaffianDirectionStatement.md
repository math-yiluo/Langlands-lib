# An extra centralizer direction in even orthogonal type

`Langlands.Endoscopy.Tempered.PfaffianDirectionStatement` derives the
matrix direction paired with the even orthogonal Pfaffian coordinate for
the regular orbital comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Let $F$ be a complete nontrivially normed field of characteristic zero.
Use the entrywise supremum norm on matrices of size $2m+2$ with indices
paired by a bijection $e$ from $\mathrm{Option}(\mathrm{Fin}(m))\times\{0,1\}$.
Let $B$ be symmetric and invertible. Put
$P(X)=\operatorname{pfaffianSum}(e,BX)$ and call $Y$ skew for $B$ if
$Y^tB=-BY$.

There exists a continuous matrix function $Z$ with values skew for $B$.
At every $X$, the function $P$ has a strict Fréchet derivative $q$ such that
$q(Y)=\operatorname{tr}(Z(X)Y)$ whenever $Y$ is skew for $B$. For $c\ne0$,
$Z(cX)=c^m Z(X)$. For $g^t B g=B$, $\det g=1$, and $h=g^{-1}$,
$$
P(gXh)=P(X),\qquad Z(gXh)=g Z(X) h.
$$
If $X$ is skew for $B$, then $Z(X)$ commutes with $X$. If in addition
$X^{2m+1}=0$ and $X^{2m}\ne 0$, the family consisting of $Z(X)$ and the
$m$ odd powers $X^{2i+1}$ for $0\le i<m$ is linearly independent over $F$.
