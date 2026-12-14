# Extension of a self-dual lattice

Let $R$ be a domain with fraction field $k$, let $i:k\to L$ be a field map carrying $R$ into a subring $O$, and let $f:B\to V$ be an $i$-semilinear map with image spanning $V$ over $L$. The submodule `extendedLattice O f Λ` is the $O$-span of the image of $\Lambda\subset B$. Finite generation and spanning pass to this lattice by induction on linear combinations.

Suppose $B$ is finite-dimensional, $\Lambda$ is a free lattice self-dual for a nondegenerate form $\psi$, and $\varphi$ is an alternating form on $V$ satisfying $\varphi(fx,fy)=i(\psi(x,y))$. Then `extendedLattice_selfDual` proves self-duality over $O$. Integrality follows by two span inductions. For the converse extend a basis of $\Lambda$ to a basis $e_j$ over $k$ and use `BilinForm.toDual` to choose $d_j$ with $\psi(d_j,-)$ equal to the $j$th coordinate. Those coordinates are integral on $\Lambda$, so $d_j\in\Lambda$. The identity
$$
x=\sum_j \varphi(f(d_j),x) f(e_j)
$$
holds on the image of $f$ and hence on its span. Alternation makes all these coefficients integral for a vector pairing integrally with the extended lattice. This argument applies in particular to extension of a reference lattice from the $p$-adic field to the period field.
