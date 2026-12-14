# Product integration from invariance of the orbit measure

`IsInvariantOrbitSection` gives conditions on a projection $p:H\to X$ and a
section $c:X\to H$ for an orbit measure $\xi$. Both maps are measurable,
$p(c(x))=x$ almost everywhere, and the fibers are exactly the translates
$j(K)y$. Right translation by each group element induces a measure-preserving
map on the base.

For right invariant $\kappa$ on $K$, `IsInvariantOrbitSection.rightInvariant`
proves right invariance of the image of $\kappa\times\xi$ under
$(k,x)\mapsto j(k)c(x)$ with measurable $j$ and s-finite factors. For a right
translation by $g$ inducing $T$, almost every $x$ satisfies
$c(x)g=j(l)c(Tx)$ for some $l\in K$. Fubini reduces the calculation to a
translation by $l$ in each slice, so the proof needs no measurable choice of $l$.

`eq_biinvariant_of_rightInvariant` derives uniqueness with a specified
normalization directly from Mathlib's measure-preserving product maps. For a
right invariant measure $\rho$ and a bi-invariant measure $\mu$, both s-finite,
the maps $(x,y)\mapsto(xy,x^{-1})$ and $(x,y)\mapsto(x,xy)$ on the product
give $\rho(s)\mu(A^{-1})=\rho(A)\mu(s)$ for measurable $s,A$. Applying this
also to $\rho=\mu$ allows cancellation when $0<\rho(s)=\mu(s)<\infty$.
`IsInvariantOrbitSection.orbitProduct` applies this calculation to obtain
`IsOrbitProduct` from equality on just such a set.
