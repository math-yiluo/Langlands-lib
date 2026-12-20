# Power images of scaled Iwahori radicals

Write $R$ for the Iwahori radical in the matrix algebra and put $J(t)=\{x\in GL_{m+1}(F):t^{-1}(x-1)\in R\}$ for $t\ne0$. Suppose $n$ is nonzero in the local field $F$. `kpScaledPowerImage` proves `KPScaledPowerImageStatement`. For any fixed locally constant complex function $\eta$ on the matrix algebra and all sufficiently small nonzero $t$, the $n$th powers of $J(t)$ constitute $J(nt)$, and
$$
\eta((nt)^{-1}(x^n-1))=\eta(t^{-1}(x-1))\qquad (x\in J(t)).
$$
The neighborhood of zero may depend on $\eta$.

## Derivation

This local observation combines compactness of the radical as in `KPEllipticTraceCharacter` with `localFieldPowerMapOpenAtOne_generalLinear`. The scaled difference of $x^n$ is the scaled difference of $x$ multiplied on the right by
$$
B(x)=n^{-1}\sum_{i=0}^{n-1}x^i.
$$
Near one, $B(x)$ is invertible and both it and its inverse are close to one. The radical is open and compact, so by local constancy a single neighborhood of the identity acts by right multiplication preserving membership and the values of $\eta$ on the radical. This gives the equivalence of membership and the value identity for every $x$ in a fixed neighborhood of one. For small $t$, $J(t)$ lies in that neighborhood and $J(nt)$ lies in its power image. Choosing a root in the neighborhood and applying the equivalence gives the reverse inclusion.
