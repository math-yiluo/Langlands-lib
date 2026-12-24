# Common frame measures and the incident mass ratio

`Langlands.Endoscopy.Tempered.DiscriminantMassStatement` gives the mass
ratio used by the regular orbital slices in the comparison of
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.
It derives this ratio from the discriminant weight with one coordinate
measure for all orbits.

Work with finite dimensional normed $Y,B$ over a complete nontrivially
normed nonarchimedean local field $F$, with their Borel sets. Let $G$
be a topological group with Borel sets acting on $Y$ and preserving a
symmetric nondegenerate bilinear form $\beta$. Take a nontrivial
continuous unitary additive character $\psi$. Fix an orbit term $T$
for a measure on $G$, put $X=T.x$, and take a function $e:Y\to G$ for
`OrbitTerm.FrameMass`. Let $d_y$ be skew-adjoint for $\beta$, continuous
in $y$ on each vector. Let $C_y:B\to Y$ be linear and continuous in $y$
in operator norm. With basis $(b_i)$ of $B$ write $c_i(y)=C_y b_i$.

Fix $s\in F^\times$, $u_n=(s^2)^n$ and $w=u_n g^{-1}X$. For every
$n\geq0$ and $g\in G$ assume
$$
 d_w(g^{-1}z)=u_n g^{-1}d_X z,\qquad c_i(w)=u_n^{k_i}g^{-1}c_i(X),
$$
where $k_i\geq0$ are integers with $\sum_i2k_i=\dim(Y/\ker d_X)$.
Assume $D=\det(\bar d_X)\ne0$ on this quotient and
$\gamma=\beta(C_X-,C_X-)$ nondegenerate. Suppose `FrameMass` holds for
$T,e,C_X$ with the self-dual measure for $\psi\circ\gamma$ and
coefficient $v\in\mathbb C$.

For any additive Haar measure $db$ on $B$ there exists a single
coefficient $a$ for `FrameMass` with $db$. For every $x$ in the closure
of the above $w$ with $C_x$ injective and $C_y(B)=\ker d_y$ near $x$,
and every compact open subgroup $L$ with right annihilator $L+C_x(B)$
for $\psi(\beta(-,d_x-))$, this coefficient satisfies
$$
 q=\frac{\mu_\beta(L)}{db(C_x^{-1}L)}\ne0,\qquad
 \frac a q=v\sqrt{|D|_F}.
$$
Here $\mu_\beta$ is self-dual for $\psi\circ\beta$ and the absolute value
is residue-normalized. The quotient $q$ is the coefficient in the
centralizer coordinates at the limiting point for this lattice normalization.
