# Semisimple support of logarithmic coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.1 p. 279, II.3.8 pp. 293–294 and III.7.1 pp. 393–394 use the kernel of
induction and distributions supported over prescribed semisimple classes.
`SourceFibreStatement` identifies two descriptions used for the coefficients in
these formulas. It is a consequence of localization and linear algebra.

For a finite set $S$ of parameter values put
$p_S=\bigvee_{c\in S}p_c$, where $p_c$ is the pullback of the neighborhood
filter at $c$ to regular indices. A test vanishes along $p_S$ precisely when it
vanishes near each of those values. For a Jordan parameter cutting out $O$ on
semisimple elements, with the indicated finite orbit representatives,
`sourceOver M O` is `geometricAt M.tests` at this filter. On the stable side
use the parameter downstairs on the group before auxiliary extension. The
stable test quotient already evaluates by stable orbital integrals. The rows
$e_i$ in these coordinates therefore give `stableOver Y O` as `stableFibre`
at the corresponding filter. The topology assumptions allow clopen localization.

Write $r$ for restriction of tests in fixed Haar coordinates. For a subspace
$D$ of distributions let $A_D=\{d\in D:\forall f,\ d(rf)=0\}$. If $D=D'$
and $e:U\simeq U'$ is a linear equivalence of coefficient spaces, `changeFibre`
identifies $U\otimes (D/A_D)$ with $U'\otimes (D'/A_{D'})$. Testing the image
at $f$ gives $e$ of the old test value. In particular this works with a change
of coordinates on logarithmic germs. The identification introduces no measure
factor. It presupposes the indicated parameters and orbit representatives and
does not construct a matching endoscopic datum.
