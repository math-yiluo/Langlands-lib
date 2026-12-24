# The discriminant weight in self-dual measures

`Langlands.Endoscopy.Tempered.IncidentWeightStatement` is a derived
normalization for the regular nilpotent comparison of
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.
It computes the ratio of volumes associated to an incident pair of
orbits, conditional on the frame and lattice hypotheses below.

Let $Y,B$ be finite dimensional normed spaces with Borel sets over a
complete nontrivially normed nonarchimedean local field $F$. Fix a
nontrivial continuous unitary additive character $\psi$ and a symmetric
nondegenerate bilinear form $\beta$ on $Y$. Take linear maps
$d_w:Y\to Y$, skew-adjoint for $\beta$, and $C_w:B\to Y$ indexed by
$w\in Y$. Fix a basis $(b_i)$ of $B$ and nonnegative integers $k_i$.
Assume continuity of $w\mapsto d_wz$ for every $z$ and of
$w\mapsto c_i(w)=C_w b_i$ for every $i$.

At $x\in Y$ require $C_x$ injective and $C_w(B)=\ker d_w$ near $x$.
At $X\in Y$ require $\dim(Y/\ker d_X)=\sum_i 2k_i$ and
$D=\det(\bar d_X)\ne0$, the determinant on that quotient. Assume $x$
belongs to the closure of the locus of points $w$ admitting $a\in F^\times$
and a linear isometry $g$ of $\beta$ with $d_w g=a g d_X$ and
$c_i(w)=a^{k_i}g c_i(X)$ for every $i$.

For a compact open additive subgroup $L$ of $Y$ assume
$$
 \{y\mid \forall z\in L,\ \psi(\beta(z,d_xy))=1\}=L+C_x(B).
$$
Then $\gamma(u,v)=\beta(C_Xu,C_Xv)$ is nondegenerate, and with the
self-dual measures for $\psi\circ\gamma$ and $\psi\circ\beta$,
$$
 \mu_\gamma(C_x^{-1}L)=\sqrt{|D|_F}\,\mu_\beta(L).
$$
Here $|\cdot|_F$ is residue-normalized. The measure on the frame space
uses the form at $X$ while the subgroup being measured uses the frame
at the limiting point $x$.
