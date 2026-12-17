# The monodromy field and the generic cameral orbit

Fix an algebraically closed field $K$, a reduced root datum in good characteristic and a geometric toral point $x$ whose Galois translates lie in its free Weyl orbit. Write $F=K((t))$. The corresponding monodromy homomorphism $\pi$ cuts out the fixed field $L$ of its kernel in the separable closure. `CameralSplittingStatement` asserts that $L/F$ is finite Galois, restriction `branchGalois` onto its Galois group is surjective, and there are tame coordinates with a primitive rotation induced by inertia.

Let $C$ be the finite cameral algebra of an arc and $B$ its normalization in $F\otimes_{K[[t]]} C$. Suppose a branch map $r:B\to D$ into the integers of $L$ satisfies `IsCameralBranch` for $x$, and the natural generic comparison from the normalization is injective. The point `genericBranch` on the generic cover extends the composite of normalization pullback with $r$. It agrees with $r$ on all of $B$, its Weyl translates are pairwise distinct, and the action of any inertia element $i$ on the point is precomposition with the action of $\pi(i)$ on functions.

This specializes the tame field construction to the pointed cameral orbit used for descent of torus points. Good characteristic makes the Weyl group order invertible, and the free orbit condition on $x$ detects equality of translates by testing polynomial functions.
