# Splitting a symmetric augmentation cocycle

Let $A$ be a commutative bialgebra over a field $k$, with counit $\varepsilon$. An `AugmentationCocycle` is a symmetric bilinear form $C$ on $A$ with $C(1,a)=0$ and
$$C(ab,c)+\varepsilon(c) C(a,b)= C(a,bc)+\varepsilon(a) C(b,c).$$
The extension has underlying space $A\times k$ and product
$$(a,x)(b,y)=(ab,\varepsilon(a)y+\varepsilon(b)x+C(a,b)).$$
The displayed identity gives associativity. The algebra map `projection` forgets the square-zero scalar coordinate.

Suppose $k$ is perfect of prime characteristic $p$, $A$ is finite-dimensional, and the augmentation ideal consists of nilpotents. If $C(a^{p-1},a)=0$ whenever $a^p=0$, then `exists_coboundary` gives a linear form $l$ with
$$l(ab)=\varepsilon(a)l(b)+\varepsilon(b)l(a)+C(a,b).$$
Indeed, $a^p=0$ forces $\varepsilon(a)=0$, so the second coordinate of $(a,x)^p$ reduces to $C(a^{p-1},a)$. Thus the projection reflects vanishing of $p$-th powers. Apply `localFrobeniusSection` and take the second coordinate of the resulting section. This is a derived splitting criterion for the bilinear error terms that arise when lifting primitive covectors.
