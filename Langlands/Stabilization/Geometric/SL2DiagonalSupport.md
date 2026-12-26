# Compact bounds on the split diagonal torus in SL₂

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 32–33 and 37–38, uses compact support of supplementary distributions.
This module proves the geometric support bound for the weighted orbital
integrals in the special case of the split diagonal Levi of $\mathrm{SL}_2$
over a nonarchimedean local field $F$. The test has compact support on the
group itself. No central quotient or regularity restriction is used.

For $t\in F^\times$, `trace_diagonalMatrix` identifies the trace of
`BinaryUpper.diagonalMatrix t` with `diagonalTrace`, the function
$T(t)=t+t^{-1}$. Inversion fixes this function. To prove
`isProperMap_diagonalTrace`, take a compact set $K\subseteq F$ and write
$O$ for the compact valuation ring. If $T(t)\in K$, then either $t\in O$
or $t^{-1}\in O$. In the latter case $t=T(t)-t^{-1}$ belongs to the
continuous image of $K\times O$ by subtraction. Thus $B=O\cup(K-O)$
contains both $t$ and, by inversion, $t^{-1}$. Under the closed embedding
of units into $F\times F^{\mathrm{op}}$ the preimage of
$B\times B^{\mathrm{op}}$ is compact. The closed set $T^{-1}(K)$ lies
in that preimage.

For a test $f$, `diagonalSupport` takes the inverse image under $T$ of
the traces of its closed support. This compact set is stable under the
Weyl action $t\mapsto t^{-1}$. Cyclicity of trace implies that if any
conjugate of the diagonal element has nonzero test value, its parameter
lies in this set.

`diagonalWeightedSupport` uses the same set simultaneously for every
quotient measure, complex scalar and complex weight on the centralizer
quotient. Outside the set, lifting a quotient point to a group element
shows that the identity-twisted orbit function vanishes pointwise, so its
weighted integral vanishes. This implication requires no integrability
condition and makes no assertion of convergence for arbitrary weights.
