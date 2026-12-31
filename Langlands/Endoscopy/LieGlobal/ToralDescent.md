# Descending a torus centralizer from one projection

Let $G$ be an affine, locally finite type group scheme over a number field $k$. Take a field extension $K/k$ and a $k$-algebra homomorphism $\pi:\mathbb A_k\to K$, for instance a place projection. The function `projectedLie` applies $\pi$ and the canonical comparison with the Lie algebra of the actual scalar extension $G_K$. For $X\in\mathfrak g(k)$ and $g\in G(\mathbb A_k)$, `projectedConjugate` applies this function to $\operatorname{Ad}(g)X$ with $X$ embedded diagonally.

`HasToralCentralizer` means that the entire Lie-element centralizer functor is represented by a torus. `ToralDescentStatement` says that if this holds for the projected conjugate in $G_K$, then it holds for $X$ in $G$ and all elements of the stabilizer of $X$ in $G(\mathbb A_k)^1$ commute.

This is a derived algebraic step for the regular elliptic support argument and the orbital expansion in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.8, p. 220 and §10.9, p. 224. The commutativity conclusion allows one to use the existence clause of `LieOrbitalStatement`.
