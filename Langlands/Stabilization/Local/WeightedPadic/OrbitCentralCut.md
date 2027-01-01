# Truncation modulo the full center

Write $G$ for the rational points of a characteristic-zero nonarchimedean
source space $X$, $Z$ for the center of $G$ and $A=Z^\alpha$ for the
fixed center. Assume the source character is admissible. For a compact
set $K\subset G$, `centralRegion` is the preimage of the image of $K$
in $G/Z$ under the projection $G/A\to G/Z$. It is defined using the
chosen representative in $G$, whose image in $G/Z$ is independent of the
choice since $A\subset Z$. `centralCut` is its complex indicator.

`OrbitCentralCut` asks for a compatible measure on $A\backslash G$ and
uses its image under inversion on $G/A$. The intermediate quotient of
$A$ by itself is compact. Given $K$ as above and compact tests $h,f$,
there must be one compact subset of $G/A$ containing the support of

$$
 \mathbf 1_{KZ}(g)\int_G \overline{f(y)}\,\omega(g)\,
 C_h(g^{-1}y\alpha(g))\,dy
$$

for every ordinary Fourier datum and orbit, where $C_h$ denotes the
normalized character integral on that orbit. Each such function must be
integrable. The proposition also asks for a sequence of compact sets
$K(x)$ indexed by integers such that the cutoffs pulled back under
inversion are eventually one on any prescribed compact subset along
every ray $x+n$. The assertion of integrability applies to arbitrary
compact truncations, including any other family used for asymptotics.
It does not assert a lattice expansion for an arbitrary exhaustion.

The model is J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2 (`waldspurger-2012-formule-traces-locale-tordue`),
§§3.1–3.2, pp. 48–49. The truncation there is compact modulo the full
split center and integration is modulo the split fixed center. This
internal variant uses the full rational center and its fixed subgroup.
The uniform support bound is motivated by `OrbitHeightSupport` and the
lattice description of the split component. Evaluating cocharacters on
one uniformizer gives a central subgroup on which rational valuations
are injective. It is stable under the twist, so bounding the valuation
of $g^{-1}\alpha(g)$ on $KZ$ should leave only finitely many translates
of a compact set modulo $A$. The support assertion uses compact tests
and goes beyond the decay estimate used on p. 49.
