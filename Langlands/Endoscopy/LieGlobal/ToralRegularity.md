# Torus centralizers and Lie regularity under scalar extension

Let $G$ be an affine connected reductive group of locally finite type over a field $k$, and let $X\in\mathfrak g(k)$. The first assertion of `ToralRegularityStatement` identifies two conditions.

* `HasToralCentralizer X` asks that a torus represent the full centralizer functor of $X$.
* `Weighted.RationalLie.RegularTorus X` asks that the Lie discriminant of $X$ be nonzero and that a maximal torus represent this centralizer.

The second assertion says that for every field extension $K/k$ and every automorphism $e$ of the affine, locally finite type group $G_K$, the second condition holds for $X$ if and only if it holds for $de(X_K)$.

This is a derived step connecting the torus centralizer obtained from regular elliptic support to regularity for the orbital expansion in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.8, p. 220 and §10.9, p. 224.
