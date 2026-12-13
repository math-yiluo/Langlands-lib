# Local integrability of the inverse square-root adjoint discriminant

`locallyIntegrable_inverseSqrtRealAdjointDiscriminant` proves local integrability for any additive Haar measure on a finite-dimensional real Lie algebra with solvable radical equal to its center. The topology is given by `realLieAlgebraNorm`. The discriminant $D$ is the absolute coefficient of the adjoint characteristic polynomial at the Lie rank. The function $D^{-1/2}$ is assigned zero at its singular points.

The proof combines induction on dimension with the rank induction of `NilpotentDiscriminantIntegrability`. When the derived ideal vanishes, the equality with the derived discriminant makes the function constant. Otherwise the derived ideal and the central quotient have nondegenerate Killing forms, so the rank induction reduces the proof to points $x$ with nonnilpotent adjoint action.

Take the semisimple part $s$ given by the adjoint Jordan decomposition. Its centralizer $M$ has strictly smaller dimension and again has central solvable radical. At $x$ the transverse action on the range of $\operatorname{ad}s$ is invertible. Use the affine centralizer chart with parameters $(q,w)$ mapping to an adjoint translate of $s+w$. The pullback `centralizerSliceInverseSqrt` is independent of $q$. By `AdjointDiscriminantSplitting` and centrality of $s$ in $M$, it equals
$$
 |\det(\operatorname{ad}(s+w)|_{\operatorname{im}(\operatorname{ad}s)})|^{-1/2}\,D_M(w)^{-1/2}.
$$
The first factor is continuous on a compact ball around $x-s$. The induction hypothesis gives integrability of the second factor there. The product and coordinate criteria in `LocalHaarIntegrability` transfer this to integrability near $x$.
