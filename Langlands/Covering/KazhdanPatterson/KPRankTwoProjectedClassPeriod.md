# Projected periods by rational conjugacy class

For a central projection $p:G\to H$ and a lift $\sigma:A\to G$ of the rational subgroup, `projectedClassPeriod` integrates `projectedClassKernel` on a window of the base quotient. The measure is the given measure on that quotient. The construction introduces no multiplicity from the fibres of $p$.

Suppose $\sigma$ is injective with discrete image $\Gamma$ and $p\circ\sigma$ has image $\Delta$. By the representative formula for the projected kernel, pulling a class term back along the projection of rational quotients gives the corresponding term on $\Gamma\backslash G$. Applying `hasSum_rationalClassKernel` at a lift gives `hasSum_projectedClassKernel` for compactly supported continuous tests.

For $G$ locally compact Hausdorff and $p$ an open quotient map, the proof of `continuous_projectedClassKernel` pulls back twice through quotient maps. In a compact neighborhood of a point of $G$, the support estimate for the twisted kernel bounds the contributing elements of $\Gamma$ by a finite set. The class embeds into $\Gamma$, so its summands have locally finite supports. Their sum is continuous.

On a Hausdorff base quotient with a Borel measure finite on compact sets, `kpProjectedPeriod_eq_sum` gives the period on any compact window as a finite sum of class periods. The index set may be any finite superset of the rational class support. The proof integrates the continuous class terms and truncates the pointwise series using vanishing outside that support. This is a consequence of the quotient and kernel identities above.
