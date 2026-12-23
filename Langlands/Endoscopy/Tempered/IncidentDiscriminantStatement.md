# A discriminant identity at a limiting orbit

`Langlands.Endoscopy.Tempered.IncidentDiscriminantStatement` compares the
centralizer Gram determinant at an orbit representative with the pairing
on a complement at a limiting point. It is derived for the regular
nilpotent comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. The intended $d_w$ is the adjoint operator at
$w$, and the frame vectors are homogeneous of degrees $k_i$.

Let $Y$ be a finite dimensional normed space over a complete nontrivially
normed field $F$. Fix a nondegenerate bilinear form $\beta$ and a family
of linear maps $d_w$ skew-adjoint for $\beta$. Assume continuity of
$w\mapsto d_w z$ for each $z$ and of the vectors $w\mapsto c_i(w)$ for
$i$ in a finite set $I$. Assume $c(w)$ spans $\ker d_w$ near $x$, and
that adjoining a fixed family $p$ to $c(x)$ gives a basis $M$ of $Y$.

At a second point $X$ assume $\dim(Y/\ker d_X)=\sum_i 2k_i$. Let $x$
lie in the closure of `frameDilationLocus`, the set of $w$ for which
some $a\in F^\times$ and some linear isometry $g$ of $\beta$ satisfy
$$
 d_w g=a g d_X,\qquad c_i(w)=a^{k_i}g c_i(X)\quad (i\in I).
$$
With $P_\beta(u,v)=\det(\beta(u_i,v_j))$ as in `framePairing`, one has
$$
 P_\beta(c(X),c(X))=\det(\bar d_X)\,
 \frac{P_\beta(M,M)}{P_\beta(p,d_xp)}.
$$
Here $\det(\bar d_X)$ is `Weighted.detModuloKernel`, the determinant
on $Y/\ker d_X$. Both numerator and denominator in the fraction are
nonzero, even when $\det(\bar d_x)=0$. No assertion of incidence for a
particular pair of orbits is needed for this conditional identity.
