# Restriction to an action with a translation cover

`CoveredRestrictionStatement` concerns separated schemes of finite type over
a field $K$ of positive characteristic different from the prime $\ell$.
Let $M$ be proper, $P$ smooth of dimension $d$, and $Z$ a product of $P$ and
$M$ in each of two coordinate systems $(p,q)$ and $(p,m)$. Let $b$ be the
geometric action determined by these presentations via `IsGeometricAction`.

Suppose a proper smooth group $G$ of dimension $e$ acts on $M$ by $a$ with
`HasTranslationCover a`. For a map $h:G\to P$ assume that, on points over
all $K$-schemes, $p(z)=h(u)$ implies $m(z)=a(u,q(z))$. This is the
compatibility needed to restrict the parameter to $G$. It makes sense even
when $P$ carries no group structure.

Then the integral of $b$ satisfies `HasCoveredShear` for $G$ in dimension
$e$. In particular there is a map from the homology complex of $G$ to that
of $P$ under which the integral agrees with the shear cap, up to the
identification of coefficient complexes in `HasCoveredShear`.

This is a derived comparison for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §7.4.2, p. 117 and the restriction along a quasi-lift
in the proof of Corollary 7.5.4, p. 124. It uses compatibility of the
integrated action with restriction of parameters and the description of
the proper group action by a product shear. The map and translation cover
are inputs here.
