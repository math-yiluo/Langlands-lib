# Resolving a kernel by a shifted mapping cone

Let $I$ and $J$ be complexes of modules for the same Harish-Chandra pair. For a comparison $f:I\to J$, `Comparison.fiber` has term $I^0$ in degree zero and $I^{n+1}\times J^n$ in degree $n+1$. Its differential sends $(x,y)$ to $(-d_I x,f x+d_J y)$, omitting $y$ in degree zero. The cochain map identity gives square zero. These signs allow inclusion of the second component to preserve the original differential on $J$.

For an exact sequence $0\to A\xrightarrow{a} B\xrightarrow{b} C\to0$, take injective resolutions $i:B\to I$ and $j:C\to J$ and assume $f^0 i=j b$. Then `fiber_resolution` gives an injective resolution of $A$. The initial kernel consists precisely of $i a(A)$ by exactness at $I^0$ and injectivity of $j$. For a cycle $(x,y)$ in degree $n+1$, choose $t$ with $d_I t=-x$. Then $y-f t$ is a cycle in $J^n$. For $n>0$ a primitive of this cycle gives the second component of a preimage of $(x,y)$. For $n=0$ write $y-f t=j b u$ by exactness and surjectivity, then use $t+i u$ as preimage. Injectivity of the binary product follows by extending both coordinates.

This is an internal implementation of the mapping cone argument for the nonnegative complexes and explicit augmentations of `CohomologicalInduction`.
