# The descent cocycle and torus equivalence

`Langlands.Stabilization.Descent.descentChart` proves `DescentChartStatement`
for global data presented in one [descent chart](DescentChart.md). Write
$u_w=j(t(w))^{-1}r(w)$ for the chosen lift's matrix coordinate and
$\widetilde s=j(s)\widehat\theta$ for the twisted element. The pair is
$(a,b)=(q\circ t,p(s))$. The presentation gives continuity of $a$ and the
chart identifies this with regularity in `TorusComplex.IsCycle`.

## The cycle equations

If $(y,w)$ lies in the global subgroup, then $(z,w)$ lies there exactly when
$zy^{-1}$ lies in its dual $\widehat G'$. Indeed, the quotient of the two
lifts lies over $1$. The intersection hypothesis gives
$j^{-1}(\widehat G')\subseteq\ker q$. Conversely, every twist-fixed torus
matrix commutes with $\widetilde s$, so the identity component of the fixed
torus lies in the identity component of the centralizer of $\widetilde s$. This proves the
reverse inclusion in `kernel_iff`.

Applying the fibre test with $y=u_w$ shows that $(j(c)^{-1}r(w),w)$ lies in
the subgroup precisely when $q(c)=a(w)$. The product $u_w u_v$ has this form
over $wv$ with $c=t(w)\sigma_w(t(v))$. Equivariance of $q$ now gives

$$a(wv)=a(w)\,w(a(v)).$$

Let $z(w)$ be the datum's actual conjugation cocycle. In `obstruction`,
expand $\widetilde s u_w\widetilde s^{-1}=z(w)u_w$ using that the twist
commutes with $r(w)$ and that $r(w)$ acts on the torus by $\sigma_w$.
Commuting the torus factors and using centrality of $z(w)$ gives

$$j\big(t(w)\theta(t(w))^{-1}s\,\sigma_w(s)^{-1}\big)=z(w).$$

The element inside $j$ therefore belongs to $\ker p$. The differential
formula and equivariance of $p$ give the second equation

$$d(a(w))=b^{-1}w(b).$$

## Comparing two presentations

Write $(a',b')$ for the second pair. For fixed $x\in T$, the condition
$b'=b\,d(q(x))$ says exactly that $j(x)$ conjugates the twisted elements
up to a factor in the dual centre. Under this condition conjugation carries
the first centralizer into the second. It is continuous and fixes $1$, so
it also carries the identity component into the second identity component.
Applying the argument to the inverse gives equality of the conjugated dual
with the second dual.

Each fibre is a right translate of its dual. Consequently `groups_iff`
reduces equality of the conjugated global subgroup with the second subgroup
to membership of the conjugated lift over each $w$. Its torus coordinate is
$t(w)x^{-1}\sigma_w(x)$. By the fibre test this gives exactly

$$a'(w)=a(w)\,q(x)^{-1}w(q(x)).$$

Together the two conditions say $(a',b')=(a,b)\,\partial q(x)$. Since $q$
is surjective, every total boundary arises this way. Thus torus equivalence
is equivalent to equality of classes, expressed on representatives by the
existence of a total boundary.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.6.4, pp. 837–838 (cochain and change by $x$) and
839–841 (comparison of data and central cocycle). The fibre argument uses
the given presentations. The construction of the chart and the comparison
of Weyl terms in (1) on p. 840 lie outside this criterion.
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
