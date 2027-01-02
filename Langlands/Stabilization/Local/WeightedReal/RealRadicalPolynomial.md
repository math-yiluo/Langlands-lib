# Root denominators in the radical substitution

`RealRadicalPolynomialStatement` concerns the inverse change of variables on a real twisted parabolic with Levi chart $D$ and unipotent radical $U$. Write $j$ for the Levi inclusion, $i$ for the radical inclusion and $D(m)=j(m)z_D$. Let $T$ be the nonzero restricted roots of the given height realization. Assume that in the Lie algebra of $U$ the subspaces on which conjugation by $j(\exp H)$ acts by $e^{\langle\beta,H\rangle}$ for all $H$, with $\beta\in T$, span the whole space.

Fix $p$ in the Levi. There is a neighborhood of zero in height space with the following property. On any parameter set $Y$ take heights $h_y$ in this neighborhood away from the walls of $T$, points $v_y$ in the twisted Levi orbit of $p$, and targets $u_y\in U(\mathbb R)$. Set $m_y=\exp(h_y)v_y$. The equation
$$
 i(n)^{-1}D(m_y)\theta(i(n))=j(m_y)i(u_y)z_D
$$
has a unique solution $n=g_y$. If a real algebra of parameter functions contains every regular function of $v_y$ and of $u_y$, every smooth function of $h_y$ and all reciprocals $\langle\beta,h_y\rangle^{-1}$ for $\beta\in T$, it contains every regular function of $g_y$. The neighborhood is uniform over the orbit. No regular dependence of a choice of elements conjugating $p$ to $v_y$ is assumed.

This is a derived algebraic step for the real twisted version of Arthur's radical substitution in *The local behaviour of weighted orbital integrals*, §3, pp. 236–239. The displacement uses the inverse of the twisted adjoint action on the radical, and the target for that displacement is the inverse image of $u_y$ by the fixed action of $z_D\theta$. The determinant is constant along twisted Levi classes. On root spaces the inverse differential scales by negative exponentials, so its displacement determinant has only linear root factors and a smooth unit near zero. `RealPolynomialDisplacementStatement` explains the passage from these data to a solution over the same algebra. This result concerns regular heights and does not give estimates or a limit at a wall.
