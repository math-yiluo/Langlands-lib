# Trace weights on a real label space

`kpPacketLabelWeight` proves `KPPacketLabelWeightStatement`. Fix a genuine discrete constituent, a pairwise orthogonal family of irreducible summands, and a real label function $d$. For a genuine member $X$ sharing the fixed constituent's local models away from a sufficiently large finite set $S$, the contribution at label $a$ vanishes unless $a=d(X)$. At that label it equals

$$
\left(\prod_{p\in S}\operatorname{tr}\tau_p(f_p)\right)
\operatorname{tr}(Y^*Y),
$$

where $Y$ integrates the manifold test on an irreducible occurrence of the pure archimedean subgroup inside $X$. The hypothesis requires trace class of every tested operator on the label spaces, with the outside projection on the right. Trace class of $Y^*Y$ is a conclusion.

## Proof

The cofinite assertion `kpCommonSphericalModels` gives a single exceptional set for all such $X$. The label actions preserve norms by restriction. Continuity of the ambient orbits gives continuous local orbits and joint continuity of the unitary archimedean action on every label space.

Choose the archimedean occurrence using `kpGenuineArchimedeanFactor`. Its common finite level and the spherical lines outside $S$ give the hypotheses of `kpAmbientSummandTrace` after transporting the embeddings at $S$ along the local cover equivalences. The inclusion of $X$ into the space at $d(X)$ is isometric and intertwines the finite and archimedean actions. `PositiveOccurrence.positive` shows that it also intertwines the positive integrated tests. The ambient trace theorem now yields trace class on the occurrence and the product formula for the compression to $X$. Finally `kpDiscreteTraceWeight_label` identifies this compression with the desired weight when the labels agree and gives zero otherwise.
