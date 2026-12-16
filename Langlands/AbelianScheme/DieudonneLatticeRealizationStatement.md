# Realizing a stable Dieudonné lattice

Fix a Dieudonné realization over a perfect field of characteristic $p$. Let $A$ be an abelian scheme over this field and $N$ a full Witt lattice in the rational Dieudonné module of its $p$-divisible group. Assume that both Frobenius and Verschiebung preserve $N$.

`DieudonneLatticeRealizationStatement` asks for an abelian scheme $B$ and a rational isomorphism $e$ from $B$ to $A$ under which the integral Dieudonné module of $B$ has image exactly $N$. Contravariance means that the map on Dieudonné modules is induced by $e^{-1}$. The equality of sets specifies the image in the given rational space, including its scale.

This formulation arises from changing the integral structure in a fixed isogeny class. The two stability conditions allow the lattice to carry the restricted Dieudonné operators. The intended link to `PDivisibleIsogenyRealizationStatement` is to clear powers of $p$ in the inclusion of the lattice and its inverse after extending scalars.
