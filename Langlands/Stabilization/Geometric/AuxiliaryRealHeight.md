# Joint bounds on auxiliary valuation heights

Arthur, *A stable trace formula III*, §2, pp. 23–26 and §3, pp. 39–41, restricts the exceptional places by the map on relative heights and uses one exceptional factor in (3.12′). This module gives a lattice estimate for projected heights in that construction. It uses the ordinary coordinates from `Ordinary.Spectral.ValuationLattice`, the comparison from `LocalAuxiliaryValuation` and the compactness result of `ProjectedHeight`.

For a connected reductive group $M$ over a nonarchimedean local field, `valuationReal` embeds the ordinary valuation lattice additively in the real dual of the rational character group. First invert `ordinaryLogEquiv` with the identity twist. `ordinaryReal` regards the resulting function on fixed characters as a functional on all characters. Additivity on characters follows by choosing a point realizing the logarithm, and every character is fixed, which gives injectivity. `valuationReal_height` identifies the result on the ordinary chart with `padicHeight`. Thus the coordinate at $\chi$ on a point $x$ is $\log |\chi(x)|$, with a uniformizer of absolute value $1/q$ for residue cardinality $q$.

For an auxiliary extension let $h$ be `projectedValuation`, the pullback of the base valuation chart. Write $j$ for `baseReal`, the real embedding on the base group. Then $j(h(x))$ is the logarithmic height of the projection of $x$. An auxiliary chart equal to this chart admits `HeightComparison` with `fullValuation`. If a linear map $p$ kills the base logarithms of lifts of the centre, then $p\circ j$ is invariant under the induced shifts of the valuation lattice.

Let $p,r$ have finite-dimensional Hausdorff real topological vector space targets and suppose $(p,r)$ is injective. Suppose $r(j(y))=\sigma(a(y))$ for a map $a$ on valuation indices and any map $\sigma$ on its codomain. `finite_projected` proves finiteness of the attained heights $y$ satisfying
$$
 p(j(y))\in K,\qquad a(y)\in S
$$
for compact $K$ and finite $S$. A linear left inverse of $(p,r)$ carries $K\times\sigma(S)$ to a compact set. By `finite_padicHeight` this set contains only finitely many logarithmic heights of base points. Injectivity of $j$ gives the assertion.

In `finite_relative`, let $i:M\to G$ be a homomorphism over the global field with local base change at $b$. Assume an injection $t$ of the base real dual of the auxiliary datum into the local real dual of $M$. Take $p$ to be $t$ followed by the local-to-global map and a linear projection $\pi$, and $r$ to be $t$ followed by the local ambient map for $i$. Assume injectivity of `projectRelative b i`, trivial kernel of $\pi$ on the global relative height space, connected reductivity of the local ambient group and the stated compatibility with $a$ and $\sigma$. The injectivity of `jointHeight` then supplies the preceding estimate. These hypotheses concern maps of real height spaces and do not require a homomorphism from the auxiliary extension into $G$.
