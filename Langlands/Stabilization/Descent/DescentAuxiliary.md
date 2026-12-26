# The two character tests in VII.7.4

`DescentAuxiliaryStatement` is a derived step for the inner average of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.1(3), p. 872, and VII.7.4, pp. 876–878.

Fix a class $y$ and write $Y$ for its weighted transfer at the identity
representative, with weight $h=\omega(h[y])$. Use the following inputs.

* In the topological group $I$ modeling $I_\star(\mathbb A_F)$ let $V$
denote the distinguished subgroup and $M$ a subgroup on which the two
characters agree. The intended generators of $M$ include rational points,
outside compact subgroups and the central and simply connected images
used below. Require $M\vee V$ open and $M\vee V\vee j(X)$ dense. These
are sufficient topological hypotheses for the generation argument,
abstracting the use of VII.7.4(2)–(4) and the compact comparisons.
* At the auxiliary places $V'\setminus V$ let $p:X\to U$ be the quotient
with kernel $Z\vee SC$, modeling the centre and simply connected image
in the denominator on p. 872. A section $s$ takes $1$ to $1$. The map
$j:X\to I$ carries both subgroups into $M$. Put $r(t)=j(s(t))$.
* Require stable determination for the original matching rows of $Y$ and
matching transfer $T_t$ for each auxiliary normalization on the same
source. Every original regular row is regular for these transfers, with
its coefficient vector scaled by $\omega_{\bar H}(r(t))^{-1}$, as given by
the local ratio calculation on p. 877.
* At the distinguished places assume for each $a\in V$ permutations of
the original row supports. Upon applying the permutation, coefficients
scale by $\omega_{\bar H}(a)^{-1}$ and orbital values of the test by
$\omega(a)$. These are the row versions of the action hypotheses on
p. 876, with arguments moved forward.

The first conclusion is algebraic generation of $I$ by $M,V,r(U)$. The
section suffices modulo the kernel of $p$, and an open dense subgroup is
the whole group. The second is equality of the two character actions on
$Y$'s weighted value for $a\in V$, by reindexing each matching row.

The third conclusion is the equality
$$
 T_t[f]=\omega_{\bar H}(r(t))^{-1}T[f]
$$
where $T$ is the original transfer. In the line beginning “Donc” following
the factor ratio on p. 877, the printed right side repeats $\bar f[y,u]$.
The ratio just computed, the sum immediately below and VII.7.8(4) on
p. 896 give the identity representative $\bar f[y,1]$ there. Here the
equality follows from linearity in the coefficient vectors and stable
determination.

Finally the ratio $\omega/\omega_{\bar H}$ pulled back by $j$ is trivial
on the kernel of $p$. The last conclusion supplies the unique character
$\sigma$ on $U$ with these values on representatives and gives
$$
 \omega(r(t))h\,T_t[f]=\sigma(t)Y.\mathrm{value}.
$$
No finiteness assumption on $U$ is needed until summing. The construction
of the groups, geometric actions, normalization rule and verification of
the topological hypotheses are separate from this implication.
