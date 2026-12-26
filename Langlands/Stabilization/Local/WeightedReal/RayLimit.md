# Limits on regular rays

This supplies the estimate used on p. 500 of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.2.3.
`ray_limit` proves convergence of a logarithmic representative to the
specified constant along each ray $e^{-t}H$ with $H$ regular
(`Regular`), meaning that all the forms of the finite root set are
nonzero on $H$.

The bound may initially hold for another function with the same germ.
`transfer_bound` uses equality off a null set near zero. A logarithmic
representative is continuous at every regular point
(`representative_continuous`), hence on each open domain of the bound,
since the domains avoid every root hyperplane. A strict violation sufficiently
near zero would persist on a neighborhood of positive volume contained
in the exceptional null set. This gives the bound pointwise on the domain
near zero, even along individual rays.

For $H$ regular, choose $C>0$ small enough for
$C\|H\|<|x_\alpha(H)|/2$ simultaneously for all roots. For $|y|<1/2$,
the estimate $|\exp y-1-y|\le y^2$ implies
$|\exp y-1|\ge |y|/2$. Thus the ray eventually lies in the domain for
$C$, as shown by `ray_domain`. Its norm tends to zero, so the positive
power bound proves the limit.
