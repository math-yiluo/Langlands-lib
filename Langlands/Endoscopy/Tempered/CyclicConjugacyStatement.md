# Rational cyclic nilpotent orbits in split types B and C

`Langlands.Endoscopy.SplitBC.CyclicConjugacyStatement` uses the split
symplectic or split odd special orthogonal matrix group $G$ of rank $n$
over any field $F$ of characteristic zero in universe zero. Write $d$ for
its defining dimension, $2n$ or $2n+1$, respectively. Fix nonzero
coefficients $c_i$ for the opposite simple root vectors of Appendix A.3.
For $a\in F^\times$, `principalWeight` replaces $c_{n-1}$ by $ac_{n-1}$
when $G$ is symplectic and $n>0$, leaving every other coefficient alone.
In the odd orthogonal case it leaves all coefficients unchanged.
`principalRepresentative` is the resulting sum $Y_a$ in the Lie algebra.

For $X$ in the Lie algebra, the vanishing condition
$$ X^k=0 \quad\Longleftrightarrow\quad d\le k \qquad(k\in\mathbb N) $$
holds exactly when $X$ is conjugate by $G(F)$ to some $Y_a$. In the
positive rank symplectic case $Y_a$ and $Y_{a'}$ are conjugate exactly
when $a/a'$ is a square in $F^\times$. In the other cases all the
representatives coincide. This includes the zero dimensional symplectic
space, where even the zeroth matrix power vanishes.

This algebraic description is derived for the regular nilpotent terms of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. It relates maximal nilpotence index to the opposite simple
sums in the split matrix models. It makes no choice of orbital measures.
