# The geometric cap comparison at a rational point

`ShearComparisonStatement` works over a field $K$ of positive characteristic
different from the prime $\ell$. Let $S,P,X,Z$ be separated schemes of finite
type over $K$, with $g:P\to S$ smooth of relative dimension $d$ and
$f:X\to S$ proper. Suppose $(p,q)$ and $(p,m)$ both present $Z$ as
$P\times_S X$. Take an endomorphism $b$ satisfying `IsGeometricAction` for
these presentations.

At a rational point $r$ of $S$ take the fibres $h:P_0\to P$ and $t:M\to X$
with $P_0$ separated of finite type and $M$ proper over $K$. Suppose a proper
smooth group $G$ of dimension $e$ acts on $M$ by $a$ with `HasTranslationCover a`.
Let $l:G\to P_0$ satisfy the following compatibility over all test schemes.
If $p(z)=h(l(u))$ and $q(z)=t(x)$, then $m(z)=t(a(u,x))$.

For every factorization of the underlying map of $r$ through a topologically
Noetherian scheme $Y$, the iterated pullback of `actionIntegral` for $b$
satisfies `HasCoveredShear` for $G$ and $e$. This gives the homology map and
coefficient isomorphism comparing the pulled-back action with the shear cap
on a space with a translation cover. In particular the intermediate scheme
need not be of finite type over $K$.

This is the compatibility on complexes used in passing from the cap in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117 to the
restriction of Corollary 7.5.4, p. 124 and the local calculation of §§7.6.1–2,
pp. 125–126. One uses base change at $r$, restriction on the fibre and
compatibility with composition of pullbacks. This formulation assumes the
map $l$ and the translation cover and keeps the ground field fixed.
