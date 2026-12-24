# Equivariant coordinates from a normal basis

The proof of `pairTorusCoordinates` first chooses an additive form $q:M\to F$ nonzero on every $c_i$. Each evaluation kernel is a proper subspace of $\operatorname{Hom}_{\mathbf Z}(M,F)$. Indeed, the free lattice has an integral form nonzero on the chosen character, and the integer map into $F$ is injective. The field is infinite, so finitely many such kernels cannot cover the space.

By `torusLatticeGaloisContinuity` the kernel of the Galois representation is open. `GaloisCocharacterRealization.factor` gives a finite Galois subextension $L/F$ and an action $r$ of its Galois group through which the original action factors.

In `normalCoordinates` take the normal basis of $L/F$ indexed by $\tau\in\operatorname{Gal}(L/F)$. Define $X(x)$ by its coordinate at $\tau$, namely $q(r(\tau^{-1})x)$. Left translation by $\sigma$ moves the coordinate from $\sigma^{-1}\tau$ to $\tau$, exactly the change induced by replacing $x$ with $r(\sigma)x$. This proves equivariance. The identity coordinate is $q(x)$, which proves the required nonvanishing. Finally embed $L$ into $K$ and use compatibility of restriction with this embedding.
