# Geometric twisted centres of the components of a real K-space

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, p. 16, identify the twisted centres of the components using their comparison maps. `KCentreStatement` gives the geometric identification and its coherence. It does not assert Galois equivariance.

In a pinning $p$ on component $i$, `KSpace.Centre` is the fibre of pinning-preserving origins modulo twisted conjugation by the ordinary centre, as in I.1.2, p. 4. Write $E_{ij}$ for the geometric group comparison from $j$ to $i$ and $s_{ij}$ for the image of the chosen origin. In left coordinates the space comparison sends $x$ to $E_{ij}(x)s_{ij}$. If $g$ adjusts the image of the source pinning to $p$, the map on representatives is
$$
x \longmapsto g E_{ij}(x)s_{ij}\theta_i(g)^{-1}.
$$
`KSpace.CarriesCentre` requires the same function on classes for every such $g$. The statement gives a unique equivalence satisfying this condition.

The identity works for a repeated pinned component. For three pinned components the shift is $s_{i\ell}=E_{ij}(s_{j\ell})s_{ij}$, and the composite of any two functions satisfying the condition satisfies it for the direct comparison. The pinnings may differ even when the indices coincide. Thus a change of pinning at the intermediate stage is included in the same law.
