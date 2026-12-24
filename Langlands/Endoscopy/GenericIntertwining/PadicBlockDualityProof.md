# Trace pairings and opposite Artin blocks

`padicBlockDuality` proves `PadicBlockDualityStatement` in the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean application is separate.

The proof first compares two parameters $X,Y$ equipped with a perfect bilinear pairing $B$ such that
$$
 B(X(t)x,y)=B(x,Y(t^{-1})y).
$$
Evaluating at the Weil element together with the geometric diagonal gives the required intertwining of Weil actions. For the upper unipotent subgroup, inversion changes $z$ to $-z$. Differentiating the identity at zero with `Parameter.hasDerivAt_root_linear` gives $B(N_X x,y)=-B(x,N_Y y)$. This adapts the derivative argument of `Parameter.ConjugatePairing` to two different parameters. Thus the geometric pair of $X$ is dual to that of $Y$. The Artin convention takes the dual of each geometric pair, so bidual evaluation gives the asserted isomorphism.

For the two mixed blocks, `ClassicalReflection.flatten` identifies the coordinate spaces with rectangular matrices of opposite sizes. Use `trDual` and the trace identity
$$
 \operatorname{tr}(A P B^{-1} Q)=\operatorname{tr}(P B^{-1} Q A).
$$
For the signed square, choose a conjugacy $g$ from $Z$ to the contragredient of $X$. The map $Q\mapsto gQg^t$ is invertible on the signed square. Pair $P$ with this image using `squareDual`, which is nondegenerate for $\delta^2=1$. Because $g Z(t^{-1})=X(t)^t g$, the same trace identity gives adjointness for congruence by $X(t)$.

Lastly, negating an absolute coroot negates its restriction, so the reversed pair of restricted weights again satisfies the hypotheses of `BlockPairs`. Use the two equivalences from `BlockPairs` in opposite orders and compose with the appropriate trace duality, taking the dual of the first equivalence. Only the signed-square case needs a contragredience hypothesis on the standard blocks.
