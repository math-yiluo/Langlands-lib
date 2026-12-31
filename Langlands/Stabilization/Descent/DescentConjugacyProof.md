# Proof of the rational conjugacy fibre equivalence

`descentConjugacy` carries out the change of coordinates in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.8.4(4)–(5),
pp. 920–921, and applies the component computation of (6)–(7).

Write $\partial_\sigma(g)=g\sigma(g)^{-1}$. For the comparison map
$\rho:\Gamma_F\to\Gamma$ of the chart at $y$, compatibility gives

$$
\partial_{\rho(\sigma)}(yg)
=y\partial_\sigma(g)y^{-1}\partial_{\rho(\sigma)}(y).
$$

The last factor lies in the old descent subgroup. The new subgroup is
its conjugate by $y^{-1}$, so surjectivity of $\rho$ gives the equivalence
of the old condition on $yg$ with the new condition on $g$. The same
surjectivity identifies the fixed groups. Left translation
by $y^{-1}$ transports double equivalence by conjugating the left multiplier
and retaining the right one.

Put $v=y^{-1}z$. If $v^{-1}$ sends the point to its translate by a rational
$g$, then $vg$ fixes the point, hence belongs to the full centralizer.
Right multiplication by $g$ leaves the boundary unchanged. Conversely,
if the double class of $v$ is represented by a centralizer element times a
fixed element, its additional left multiplier also belongs to the
centralizer. In detail, if $v=a(xg)b$ with $a$ in the new descent
subgroup, $x$ in the centralizer and $g,b$ fixed, then $ax$ stabilizes
the point. Hence $v^{-1}$ acts on the point as the rational element
$(gb)^{-1}$. This proves the converse for the whole double class.

Every class in (5) has a representative satisfying the new boundary
condition. Translate it back, use coverage over the conjugacy class, and
apply the double equivalence criterion. This proves surjectivity from the
specified finite fibre. Injectivity follows from the same criterion and
injectivity on the original representatives. The bijection sends $z$ to
the double class of $y^{-1}z$. Only coverage of representatives over the
specified conjugacy class is used. Applying `DescentFixedStatement` with
the component statement and the supplied diagram now gives

$$
|\mathrm{cl}^{-1}(c)|\, [Z^\Gamma:Z^\Gamma\cap y^{-1}Iy]
=|\mathrm{fix}(p)|,
$$

where $I$ is the old descent subgroup and $Z$ is the centralizer at the
new point. Here $Z^\Gamma$ denotes the rational points, using the
identification of fixed subgroups in the ambient group.
