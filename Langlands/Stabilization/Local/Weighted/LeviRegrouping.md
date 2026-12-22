# Projecting endoscopic parameters to intermediate Levi spaces

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.5(5)–(6), pp. 265–267 and II.2.6(3)–(4), pp. 268–269, an ambient parameter $t$ projects to a parameter $u$ at each intermediate Levi $l$. For example in II.2.5 one takes the image from $Z(\hat M)^{\Gamma_F}/Z(\hat G)^{\Gamma_F}$ to $Z(\hat M)^{\Gamma_F}/Z(\hat L)^{\Gamma_F}$. The input `LeviProjection L T U` records the maps $\pi_l:T\to U_l$, the ellipticity predicates and the two sets of center indices. The indices are the natural numbers used by `endoscopicFactor` in II.1.12. The parameter sets in a sum are finite and may be restricted to effective parameters.

Write $i(m,t)$ for the ambient factor with source index $m$, $i(m,u)$ for the factor at $l$, and $n(l,u)$ for the center index there. After identifying the pairs in the expansion with $t,l$ for which $\pi_l(t)$ is elliptic, the three operations are

* `column`, the contribution $i(m,t)\sum_{l\, :\, \pi_l(t)\ \mathrm{elliptic}} X(t,l)$,
* `fiber`, the sum $\sum_{t\, :\, \pi_l(t)=u}i(n(l,u),t)X(t,l)$,
* `lower`, the combination $\sum_{u\in U_l}i(m,u)h_l(u)$.

The first two sums take values in a common complex module after transfer. The third can be formed in a module particular to $l$. These definitions encode the summation once the Levi correspondence has been supplied. They make no assertion of existence of that correspondence.
