# Detecting ellipticity over an extension

`EllipticDescentStatement` gives a sufficient condition for
`EllipticContributions f` over a number field $k$. Fix an extension
$K/k$ of characteristic zero with a $k$-algebra homomorphism
$\pi:\mathbb A_k\to K$, for instance evaluation at one completion.
Let $G/k$ and $H/K$ be affine group schemes locally of finite type,
with a $K$-Lie algebra isomorphism
$$
e:\mathfrak g(K) \simeq \mathfrak h(K).
$$
For every adelic Lie vector $y$ where the complex function $f$ does
not vanish, assume `HasEllipticCentralizer` for $x=e(\pi_* y)$.
The full scheme centralizer of $x$ must be represented by a torus
$i:C\to H$. For an adjoint quotient $p:H\to A$ with affine target and
quasi-compact composite $p i$, the schematic image of $p i$ must be
anisotropic. This condition allows a split center in $H$.

For any rational $X$ and norm-one adelic group element $g$ with
$f(\operatorname{Ad}(g^{-1})X)\ne 0$, the conclusion is
`HasEllipticSpectrum X`. Thus $\operatorname{ad}X$ is semisimple and
for every rational $Y$ commuting with $X$, every eigenvalue in $k$
of $\operatorname{ad}Y$ is zero.

This is a derived criterion for the elliptic support used by
Waldspurger, *Le lemme fondamental implique le transfert* (1997),
§10.8, pp. 220 and 222. The conclusion supplies the rational hypothesis
of `ParabolicEigenvalueStatement` at every contributing vector.
