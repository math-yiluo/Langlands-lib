# Additive coordinates for principal subgroups

Let $F$ be a nonarchimedean local field, $u$ an irreducible element of its integer ring $O$, and $d=r+1$. For any positive integer $m$, `PrincipalLayer.principalHaar` proves `PrincipalLayer.PrincipalHaarStatement`. If $K_m$ is the principal subgroup in $\mathrm{GL}_d(F)$, $\mu$ is Haar measure on the general linear group, and $\nu$ is probability additive Haar on $M_d(O)$, then

$$
\mu|_{K_m}=\mu(K_m)\,(X\mapsto 1+u^mX)_*\nu.
$$

This change of variables follows from the matrix description in `KPPrincipalOrbitBound` and Haar uniqueness. The chart takes values in $K_m$ by `level_unit` and `mem_level`. Continuity follows from continuity of the entries because the compact subgroup embeds into the Hausdorff matrix space. For $a=1+u^m Y$ in the subgroup, left multiplication corresponds to $X\mapsto Y+aX$. Left multiplication by the integral unit matrix $a$ preserves additive probability Haar by uniqueness, and translation does as well. The resulting probability measure on the subgroup is left invariant. Comparing with the pullback of $\mu$ along the open subgroup inclusion and evaluating total masses gives the formula.
