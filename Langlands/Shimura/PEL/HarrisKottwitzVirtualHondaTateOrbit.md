# The unramified Frobenius orbit in the Witt fraction field

Let $J$ be the field of a `FrobeniusExtension` of degree $r$ over $\mathbb Q_p$, with generator $\tau$. For $k$ algebraically closed and perfect of characteristic $p$, write $K=\operatorname{Frac}W(k)$ and $\sigma$ for Witt Frobenius on $K$. Use `padicToWittFraction` for the scalar map.

`VirtualWittOrbitStatement` gives an embedding $f:J\to K$ over $\mathbb Q_p$ and a permutation $e$ of the indices $0,\ldots,r-1$ such that $\sigma^i f=f\tau^{e(i)}$. This elementary comparison permits reindexing cyclic norm products in the scalar extension of a commutative algebra to $K$. It follows by lifting a primitive residue unit and counting embeddings.
