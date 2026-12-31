# Stable orbital sums under the central product

`StableCoverSumStatement` gives the Lie algebra equality at the end of Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.4, p. 63. The group $G$ plays the role of the connected centralizer and $H$ is the simply connected cover of its derived group. Work over a nonarchimedean local field $F$ of characteristic zero with the Waldspurger group bound for $G$. Assume reductive models $M,N$ extending the covering map, with the upper integral subgroup equal to the full inverse image of the lower one.

Choose one central product reduction with closed integral central torus inclusion. For every topologically nilpotent $Y$ there are a central torus coordinate $z$ and a topologically nilpotent covering coordinate $X$ with $Y=LX+Cz$, where $L,C$ are the corresponding differentials. Take finite families $y_i,x_r$ representing all rational orbits of the geometric classes of $Y,X$ respectively, tested over the separable closure. Each representative must have nonzero Lie discriminant and full Lie element centralizer represented by a maximal torus.

One can assign to each $r$ an index $p(r)$ and an element $a_r$ of $G(F)$ satisfying $a_r^{-1}\cdot y_{p(r)}=Lx_r+Cz$. For **any** such assignment and any lower orbit measures $m_i$, there exist upper measures $n_r$ compatible in the sense of `CoverTorusMeasures`. Ambient Haar measures give volume one to the respective integral groups. On the stabilizers the local exponential coordinates transport the product of the central measure and the upper stabilizer measure by multiplication followed by conjugation by $a_r$. The central group measure gives its integral subgroup volume one.

For every such compatible family all integrands are integrable and
$$
\sum_i O^G_{y_i}(1_{\mathfrak m};m_i)
=1_{\mathfrak o_Z}(z)\sum_r O^H_{x_r}(1_{\mathfrak n};n_r).
$$
Here the three tests are indicators of the Lie lattices of $M$, the central torus model and $N$. The orbit integrals use the inverse adjoint action on left stabilizer quotients, without a discriminant multiplier. The equality permits an arbitrary choice of stabilizer measures downstairs with the indicated transport upstairs. Interpreting the sums as stable orbital integrals uses a coherent choice on the lower stable class. The statement does not construct the finite families of representatives.

The argument combines the geometric central shift and lattice comparison with a partition of each lower stabilizer quotient by the rational orbits above it. Local product normalization identifies each upper quotient measure with restriction to the corresponding part. This accounts for the splitting of rational orbits in passing to the cover.
