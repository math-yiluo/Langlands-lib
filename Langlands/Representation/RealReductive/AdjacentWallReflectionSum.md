# Reflection and the sum of adjacent wall coefficients

The function `wallJump` takes the difference of the negative half-line indicators of two real numbers, viewed in $\mathbb C$. For adjacent positive systems $\Delta_1=S\cup\{\beta\}$ and $\Delta_2=S\cup\{-\beta\}$, let $r_w$ be this difference at the normal rates of the two transferred parameters $2\rho(\Delta_i)$ at index $w$. Use $F_w$ for `symmetricWallPhase` at the chosen compact logarithm and $L_w$ for the tangential `wallOrbitWeight`, both for the given parameter. Let $D$ be $i$ times the split denominator derivative divided by the symmetric compact derivative for $\Delta_1$.

`adjacentWallCoefficient_sum` rewrites the tangential sum of `AdjacentLimitWall` as

$$
  2D\sum_w r_w F_w \exp(L_w(z)).
$$

This is an algebraic identity for every parameter. First the sign reversal of the compact denominator derivative makes the coefficient $D r_w(F_w-F_{p(w)})$, where $p$ is `wallPartner`. The two normal rates for the chamber tests are nonzero by strict dominance of twice the half sum and compact coroot transport. They both change sign under $p$, giving $r_{p(w)}=-r_w$. Reflection fixes the restricted weights even for singular parameters because the reflecting root vanishes on the kernel. Thus a change of index by $p$ makes the second sum equal to the first, accounting for the factor two.
