# The one-dimensional bound on a compact subgroup orbit

The module first records elementary properties of $D=$ `orbitPatchSet` for a subgroup $K$: it contains $x$ (`mem_orbitPatchSet_self`), it is stable under multiplication by the central image (`orbitPatchSet_central`), it is stable under conjugation $a\mapsto k^{-1}ak$ for $k\in K$ (`orbitPatchSet_conj`), and conversely $k^{-1}ak\in D$ with $k\in K$ implies $a\in D$ (`orbitPatchSet_of_conj`). The last of these is the one used below.

`orbitPatch` uses `compactConjugation` to replace each test $f$ vanishing on $X\setminus D$ by a $K$-invariant test $b$ with $q(b)=q(f)$. The set $D$ is invariant under conjugation by $K$, including inverse conjugations. Every translate of $f$ therefore vanishes on $X\setminus D$, and the average retains this vanishing.

For such a $b$, its value at $e(z)k^{-1}xk$ is $\chi(z)^{-1}b(x)$. If $b(x)=0$, the test vanishes everywhere on $X$ and $q(b)=0$. If every invariant test of the indicated support has zero value there, take $w=0$. Otherwise choose one such test $b$ with $b(x)\ne 0$ and take $w=q(b)$. From any other average $g$ subtract $g(x)b/b(x)$. The difference is invariant, has the required support on $X$, and vanishes at $x$. Applying $q$ gives the desired scalar multiple.
