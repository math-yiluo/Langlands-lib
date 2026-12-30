# The covering action scalar and the ordinary compression scalar

Fix trace cover data of rank $r+1$ over a number field with compact additive adele quotient, and a linear cuspidal index. Use the standard quotient measure on the linear determinant norm one group, transported from group-scheme points. Choose a covering quotient Haar measure $dg$ projecting to it. Use the same positive real Haar measure $\alpha$ and complex parameter $b$ on both sides. Let $t,s$ be central tests on the ordinary and covering quotient groups for their rational subgroups, with equal integrals of the respective cutoff weights.

For any Haar measure $\eta$ on the full cover and any measurable archimedean window $W$ with positive finite `ArchimedeanGL.leftHaarMeasure` mass $m(W)$, `BoxScaleStatement` asserts measurability of the inverse image of `kpTraceLinearBox W` under the full projection $\pi$ and the identity
$$
  a_{\rm cov}(\eta)\,\eta_{\mathbb R}(\pi^{-1}B(W))
  = a_{\rm lin}\,m_{\mathbb R}(W).
$$
Here $a_{\rm cov}(\eta)$ is `kpSplitActionScale` for the covering split coordinates and $s$, and $a_{\rm lin}$ is `kpTraceLinearCompressionScale` for $t$. The subscript denotes the real value of a measure. The quotient groups carry the local compactness and second countability hypotheses of these action formulas, and all measurable spaces used for Haar measures are Borel.

## Proof

Compose the full projection with the inverse of `adelicHomeomorph` to map into the group-scheme points. In split coordinates this map preserves the first factor and projects the second by `split_projection_apply`. Apply `kpTraceSplitBox` to the box in group-scheme coordinates. The ordinary volume is the common scale of the linear factors times $m(W)$ by `kpTraceLinearBoxVolume`. This common scale is the inverse of `kpLinearNormalization` after complex coercion, so it combines with the ordinary split action factor to give the ordinary compression scalar.
