# Testing incidence on a square ray by lower blocks

`Langlands.Endoscopy.Tempered.GradedIncidenceStatement` is a derived
geometric criterion for the regular nilpotent terms in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
It replaces the closure condition of `IncidentChoiceStatement` by
prescribed entries on one conjugate of the row representative.

Let $F$ be a complete nontrivially normed ultrametric field of
characteristic zero and $E/F$ a finite normed field extension with
ultrametric norm. Let a matrix subgroup $G$ act by conjugation on an
$F$-linear space $Y$ of matrices over $E$, commuting with scalar
multiplication. Assume a local exponential chart from $Y$ to $G$ at
zero, an element $x\in Y$ with $d=[x,-]$ preserving $Y$, and a left
nondegenerate $G$-invariant bilinear form on $Y$ for which $d$ is
skew-adjoint.

Assign each matrix index $i$ a level $l_i\in\mathbb N$. Suppose a
homomorphism $a:F^\times\to G$ acts on entry $ij$ by
$t^{2l_i}/t^{2l_j}$ at $t$. Require $x_{ij}=0$ unless $l_i=l_j+1$ and
$z_{ij}=0$ for $l_i<l_j$ whenever $dz=0$.

For any unit $s$ with $\|s\|<1$ and any $X\in Y$,
$$
x\in\overline{\{s^{2n}(g^{-1}\cdot X):n\in\mathbb N,\ g\in G\}}
\quad\Longleftrightarrow\quad
\exists h\in G,\quad (h\cdot X)_{ij}=x_{ij}\quad(l_i>l_j).
$$
The right hand side allows arbitrary entries on blocks of equal level,
including blocks with more than one index.
