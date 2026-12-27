# Cancellation of the root factors for two parameters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9, printed pp. 859–861, show in (4) that the ratio of the two $\Delta_{II}$ factors tends to one after the allowed changes away from $V$. `DescentRootsStatement` concerns this comparison between $j'$ and $j$. The numerator corresponds to $j'$.

For one orbit of indivisible restricted roots write $u=N\alpha(x_S[d]\nu)$, $z=N\alpha(\nu)$ and $a=a_{\alpha_{\rm res}}$. Use the field of the root and its Hecke character $\chi$. `ComparisonRoot` supplies two idele arguments with the following identities along the limiting filter, the second only in type 2,

$$
m a=u-1,\qquad p=u+1.
$$

Here $a$ is embedded diagonally. In type 1 the factor is $\chi(m)$ when the dual norm $b$ is different from one and is one otherwise, as in (5) on p. 860. In type 2, `factor` includes $\chi(m)$ when $b^2\ne 1$ and $\chi(p)$ when $b\ne1$. If $b^2\ne1$ both occur and the argument of their product satisfies $mpa=u^2-1$, giving the squared expression on p. 861. If $b^2=1$ and $b\ne1$ only the plus factor occurs. The dual norms for $j$ and $j'$ are `s` and `s'`.

`PrincipalLimits` records the regular local calculation after the modifications at finitely many places. It requires a common finite set containing the character control and the nonunit places of the principal idele, eventually containing the nonunit places of the variable idele as well. At all infinite places and the finite places of the set the character values tend to the corresponding principal values. For $m$ this is required only for $z\ne1$, with argument $(z-1)/a$. For $p$ it is required only in type 2 for $z\ne-1$, with argument $z+1$. The singular cases instead use the supplied dual-norm identities. At $z=1$ the two dual norms agree in type 1 and their squares agree in type 2. At $z=-1$ in type 2 the dual norms agree.

The conclusions give the limit one in the regular principal calculation, the type 2 product identity, the limit one of each orbit quotient and that of the ratio of finite products. No individual limit of a singular factor is required. The theorem takes the orbit data, matching identities, eventual idele formulas and regular local limits as hypotheses. It leaves the geometric construction of those data, perturbations and identification with the transfer factors to the application.
