# The Weil-class test in the initial case

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.3, p. 128, identify the zero spectral exponent by testing whether the two irreducible Weil representations are isomorphic. `InitialWeilMatchStatement` expresses just this isomorphism test in terms of labels. The spectral multiplicity assertion is separate.

Let $\rho$ and $\tau$ be irreducible complex matrix representations of a topological group $G$ of dimensions $m$ and $n$. Suppose their multisets `matrixConstituents` are singletons with entries indexed by $b$ and $c$ under the same injection into the irreducible basis. Then $c=b$ if and only if there are matrices $A$ of size $n\times m$ and $B$ of size $m\times n$ with $AB=1$, $BA=1$ and $A\rho(g)=\tau(g)A$ for all $g$.

This is an internal consequence of the constituent description of a continuous irreducible representation and the definition of the irreducible basis up to equivalence. The singleton hypotheses exclude the discontinuous case, where `matrixConstituents` is empty.
