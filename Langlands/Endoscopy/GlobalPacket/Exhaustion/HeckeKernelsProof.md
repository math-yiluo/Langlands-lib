# Approximation by compact averages

`heckeKernels` proves `HeckeKernelsStatement`. The compact averaging argument adapts the estimate of `Langlands.Representation.Archimedean.CompactLeftFiniteApproximation` to an arbitrary continuous compact family with common compact support. This allows the use of the test-preserving operations of `Langlands.Global.AdelicCompactKernelAverage` on both sides.

Take normalized Haar measure on the compact subgroup $K$ at infinity. For a continuous map $F$ from $K$ to a complex Banach space, first average against a continuous weight of mass and integral norm one concentrated near the identity. Continuity makes this average close to $F(1)$. The theorem `dense_finiteWeights_of_compactGroup` approximates the weight uniformly by a weight with finite dimensional left translate span. The change in the average has norm at most the uniform error times $\|F\|_\infty$. The finite translate property passes to the underlying scalar functions by the linear map forgetting continuity.

Apply this to $F(k)(x)=f(k,x)$ on a common compact support $S$ in the second variable. Evaluation at $x\in S$ commutes with integration. Off $S$ the error vanishes, so a uniform tolerance of $\epsilon/(1+\operatorname{vol} S)$ gives integral error less than $\epsilon$.

Write $j$ for the embedding of $K$ into the adelic group. Average $h(xj(k))$ on the right, then average the resulting $r(j(k)^{-1}x)$ on the left. The supports for the two steps lie in $\operatorname{tsupp}(h)j(K)^{-1}$ and $j(K)\operatorname{tsupp}(r)$ respectively. Allow half the desired error at each step. The first average gives right finiteness and the second preserves it while adding left finiteness. Both preserve smooth test functions.

For a translate family $v_k$ spanning a finite dimensional space $S'$, the coefficient $k\mapsto v_k(x)$ is the image of evaluation at $x$ under the linear map $(S')^*\to\mathbb C^K$ induced by $k\mapsto v_k$. Take the sum of the two resulting coefficient spaces and intersect both open finite stabilizers with the prescribed finite level. With identity twist and trivial central subgroup this gives the Hecke bound and membership in the module.

Finally `exists_normalizedAdelicTestFunction` provides a real probability kernel in the given identity neighbourhood. Apply the approximation just proved to its complexification. `HeckeLevelsStatement` extends any requested finite set to a level containing the approximant and identifies the identity-symmetric module with the entire Hecke module.
