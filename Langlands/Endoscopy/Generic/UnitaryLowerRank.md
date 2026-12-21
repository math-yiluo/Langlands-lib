# Lower commutator rank for a quasi-split unitary group

`UnitaryLowerRankStatement` gives the rational dimension estimate for
lower nilpotent orbital integrals in the scaling argument of AGIKMS
(arXiv:2410.13504v3, Appendix D.3, pp. 183–184). It comes from comparing
the rational and quadratic-extension commutator images in the signed
antidiagonal model of `UnitaryRegular`.

Let $F$ have characteristic zero and take a nonsquare $a\in F^\times$.
Use the model $E=F[\tau]/(\tau^2-a)$, with conjugation sending $\tau$
to $-\tau$. For $n>0$, let $J$ be the signed antidiagonal with entries
$(-1)^i$ in rows numbered from zero. Put

$$
V=\{Y\in M_n(E):\overline Y^tJ+JY=0\}.
$$

For $x\in V$ with $x^{n-1}=0$, the image of $Y\mapsto xY-Yx$ from $V$
to $M_n(E)$ has dimension over $F$ strictly less than $n(n-1)$.
