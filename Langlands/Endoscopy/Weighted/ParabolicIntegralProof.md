# Integrating a separated weight in parabolic coordinates: proof

`parabolicIntegral` proves [ParabolicIntegralStatement](ParabolicIntegral.md).
Fix `D : ParabolicMeasures B C A H`, a continuous character $\omega$ of $G$,
a continuous $c:K\to\mathbb C$ and a Schwartz–Bruhat test $f$ on $X$. Write
$i,j$ for the inclusions of the Levi group and the twisted Levi space, and
$$
 g(y)=\int_{U\times K} f(k^{-1}j(y)uk)\,\omega(k)c(k)\,du\,dk ,
$$
which is `D.compactConstant ω c f`. Here $k^{-1}xk$ stands for `B.conj k x`.
The two conclusions are proved separately.

## The test property

Let $Q\subseteq Y\times U$ be `ParabolicChart.conjPreimage (tsupport f)`, the
set of pairs $(y,u)$ such that $k^{-1}j(y)uk$ lies in the closed support of
$f$ for some $k\in K$. It is compact by `ParabolicChart.isCompact_conjPreimage`:
it is the preimage, under the closed embedding $(y,u)\mapsto j(y)u$, of the
image of the compact set $K\times\operatorname{tsupport}f$ under
$(k,x)\mapsto kxk^{-1}$.

*Support.* If $y$ is not in the first projection $\mathrm{pr}_1(Q)$, the
integrand of $g$ at $y$ vanishes identically
(`ParabolicChart.integrand_eq_zero`), so $g(y)=0$. This is
`ParabolicMeasures.compactConstant_eq_zero`. Hence the support of $g$ lies in
the compact set $\mathrm{pr}_1(Q)$, and `HasCompactSupport.intro` in the
Hausdorff space $Y$ gives `ParabolicMeasures.hasCompactSupport_compactConstant`.

*Local constancy.* Fix $y_0$. The function
$(y,u,k)\mapsto f(k^{-1}j(y)uk)$ is locally constant on $Y\times U\times K$,
as the composite of the locally constant $f$ with the continuous map
`ParabolicChart.continuous_conjRight`. Around every point $(y_0,u,k)$ it
therefore agrees with $(y,u,k)\mapsto f(k^{-1}j(y_0)uk)$. Since
$\mathrm{pr}_2(Q)\times K$ is compact, the tube lemma
(`IsCompact.eventually_forall_of_forall_eventually`) gives a neighbourhood of
$y_0$ on which $f(k^{-1}j(y)uk)=f(k^{-1}j(y_0)uk)$ for all
$(u,k)\in\mathrm{pr}_2(Q)\times K$. For $u\notin\mathrm{pr}_2(Q)$ both values
vanish by the definition of $Q$. On this neighbourhood the integrands of $g(y)$
and $g(y_0)$ agree at every point, because the factors $\omega(k)c(k)$ do not
depend on $y$. Thus $g(y)=g(y_0)$. This is
`ParabolicMeasures.isLocallyConstant_compactConstant`. The argument follows
`ParabolicChart.isLocallyConstant_constant` and uses no continuity of $\omega$
or $c$. Unlike `ParabolicChart.constant`, $g$ carries no factor `P.root y`, so
the local constancy of `root` is not needed.

## The weighted identity

Let $p$, $A\le$ `C.centralizer p`, $H\le$ `B.centralizer (j p)`, the Jacobian
$a$, the invariant functions $v,w$ and the separation hypothesis be as in the
statement, and let $F$ and $L$ be the two `twistedIntegrand`s, on $H\backslash G$
and on $A\backslash M$:
$$
 F(Hx)=f(x^{-1}j(p)x)\,\omega(x)w(x),\qquad
 L(Am)=g(m^{-1}pm)\,\omega(i(m))v(m).
$$
Assume $F$ is integrable for $\nu_H$ (`D.r.ν`).

*Pullback to Iwasawa coordinates.* Put $\sigma=\nu_A\otimes(du\otimes dk)$ on
$(A\backslash M)\times U\times K$ and $q(Am,u,k)=H\,i(m)uk$, the map
`quotientProductMap`. `ParabolicChart.quotientMeasure`, applied to the Iwasawa
formula `D.iwasawa` and the measure preserving identification `D.e` of the two
stabilizers, gives $q_*\sigma=\nu_H$. The map $q$ is continuous
(`continuous_quotientProductMap`), hence measurable. So
`integrable_map_measure` turns the integrability of $F$ into integrability of
$F\circ q$ for $\sigma$, and `integral_map` and Fubini (`integral_prod`) give
$$
 \int_{H\backslash G}F\,d\nu_H=\int_{A\backslash M}\int_{U\times K}
 F(q(x,s))\,ds\,d\nu_A(x).
$$

*The inner integral.* Fix $x=Am$, let $y=m^{-1}pm$ (`C.conj m p`) and let
$n_y$ be `ParabolicChart.commutator y`. By `ParabolicChart.conj_iuk`,
$$
 (i(m)uk)^{-1}j(p)\,i(m)uk=k^{-1}j(y)\,n_y(u)\,k .
$$
Let $h(u,k)=f(k^{-1}j(y)uk)\,\omega(k)c(k)$ be the integrand of $g(y)$. Then
$$
 F(q(Am,u,k))=\omega(i(m))\,v(m)\,h(n_y(u),k)\qquad\text{for all }(u,k).
$$
If $f$ vanishes at the point above, both sides are $0$. Otherwise the
separation hypothesis gives $w(i(m)uk)=v(m)c(k)$. Moreover
$\omega(i(m)uk)=\omega(i(m))\omega(k)$, since $U\le\ker\omega$. The first
part of `ParabolicChart.Jacobian` at $m$ says $(n_y)_*du=a^{-1}du$. With
`Measure.map_prod_map` this gives
$(n_y\times\mathrm{id})_*(du\otimes dk)=a^{-1}(du\otimes dk)$. The function $h$
is continuous because $f$, $\omega$, $c$ and the twisted actions are, so
`integral_map` applies and
$$
 \int_{U\times K}h(n_y(u),k)\,du\,dk=a^{-1}\int_{U\times K}h=a^{-1}g(y).
$$
Hence $\int F(q(Am,s))\,ds=a^{-1}\,\omega(i(m))v(m)\,g(m^{-1}pm)=a^{-1}L(Am)$.
Since $a>0$, this says $L(x)=a\int F(q(x,s))\,ds$ for every $x$.

*Conclusion.* By `Integrable.integral_prod_left`, $x\mapsto\int F(q(x,s))\,ds$
is integrable for $\nu_A$, so $L$ is integrable. Finally
$$
 a\int F\,d\nu_H=a\int\!\!\int F(q(x,s))\,ds\,d\nu_A
 =\int L\,d\nu_A .
$$

The second part of `ParabolicChart.Jacobian`, invariance of `root` along the
orbit, is not used, since $g$ has no `root` factor. The triviality of
$\omega$ on $H$ and the invariance of $v,w$ enter only through the definitions
of $F$ and $L$. The argument follows the proof of `parabolicOrbit`, with the
weight $v(m)c(k)$ carried through the change of variables. It treats a single
summand at a fixed point, as in the integration step following (6.2) of
Arthur, *The local behaviour of weighted orbital integrals*, pp. 251–252, used
for the deformed weights of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–196.
