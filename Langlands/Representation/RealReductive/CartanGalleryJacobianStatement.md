# The parameter Jacobian in positive root directions

`Langlands.RealReductive.CartanGalleryJacobianStatement R` is a conditional linear algebra statement about variations of a `Gallery.Run`. Denote the successive endomorphisms by $T_i$, the left multipliers by $M_i$, the parameters by $s_i$, and the root diagonal entries by $z_i$. Write $E_j$ for the original basis vector in crossing position $j$, $H_i$ for the coroot and $[\cdot]_i$ for the basis coordinate at position $i$.

Suppose a family of endomorphisms $V_{ij}$ and a complex matrix $J$ satisfy

$$V_{0j}=T_0\operatorname{ad} E_j,\qquad J_{ij}=-[V_{ij}H_i]_i/2,\qquad J_{ij}=0\implies V_{i+1,j}=M_i V_{ij}.$$

These hypotheses express the initial directions, linearization of the parameter and propagation along a direction in which the current parameter is stationary. They are the only variation hypotheses, and the statement does not assert existence of differentiable lifts.

Then $J$ is lower triangular with diagonal $z_i$. Its determinant is the nonzero product of those entries. For the absolute positive minors $Q_i$ the result gives

$$Q_n |\det J|^2=Q_0\left(\prod_i \max(1,|s_i|)\right)^2.$$

This internal consequence of the gallery order and variation formulas identifies the positive root factor of the Jacobian.
